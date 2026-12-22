import Whitefoot.TypeProof.ArgumentColumns
import Whitefoot.TypeProof.ConstArgs

/-! # Reading the concrete instance key

Each function argument is a new instance. Once the kind order is
known, the type count determines the split of its token lists, and the
three columns determine the whole argument list.
-/

namespace Kernel.L3

open Modules (Inst TyRef)

variable {xs ys : List Argument} {inv : Inventory}

/-! ## The order of kinds in well-formed lists -/

mutual
/-- `sameKinds` imposes no restriction on two well-formed lists of one
header, including different capacity forms inside them. -/
theorem same_kinds (sc : NameScope) (ks ls : List Kind) (xs ys : List Argument)
    (x : fullList sc ks xs = true) (y : fullList sc ls ys = true)
    (kinds : xs.map Argument.kind = ys.map Argument.kind) : sameKinds xs ys = true := by
  cases xs with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [fullList, Bool.and_eq_true] at x y
      obtain ⟨kind, rest⟩ := List.cons.inj kinds
      rw [sameKinds, Bool.and_eq_true]
      exact ⟨same_kind sc ks ls a b x.1 y.1 kind, same_kinds sc ks ls xs ys x.2 y.2 rest⟩
termination_by sizeOf xs

theorem same_kind (sc : NameScope) (ks ls : List Kind) (a b : Argument)
    (x : fullArgument sc ks a = true) (y : fullArgument sc ls b = true)
    (kind : a.kind = b.kind) : sameKind a b = true := by
  cases a <;> cases b <;> try exact beq_iff_eq.mpr kind
  · rename_i d as' e bs
    rw [sameKind]
    by_cases same : d = e
    · subst e
      by_cases len : as'.length = bs.length
      · rw [fullArgument, Bool.and_eq_true] at x y
        simp [same_kinds sc ks ls as' bs x.2 y.2 (nominal_kinds x.1 y.1 len)]
      · simp [len]
    · simp [same]
  · rename_i r as' q bs
    rw [sameKind]
    by_cases same : r = q
    · subst q
      rw [fullArgument, Bool.and_eq_true] at x y
      have kinds := (beq_iff_eq.mp x.1).symm.trans (beq_iff_eq.mp y.1)
      simp [same_kinds sc ks ls as' bs x.2 y.2 (Option.some.inj kinds)]
    · simp [same]
termination_by sizeOf a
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

mutual
/-- A function argument's key writes the tokens the same argument has inside
a type. -/
private theorem key_tokens (r : Modules.DeclRef) (xs : List Argument) (closed : closedArgs xs = true) :
    Inst.toTyRef ⟨r, keyTys xs, encodeFns xs⟩ =
      (FnTy.fn r (typeParts xs) (constants xs) (fnParts xs)).toTyRef 0 := by
  have types (ts : List Ty) : (ts.map (Ty.toTyRef 0)).flatten = Ty.toTyRefList 0 ts := by
    induction ts <;> simp [Ty.toTyRefList, *]
  obtain ⟨tokens, len⟩ := keys_tokens xs closed
  simp only [Inst.toTyRef, FnTy.toTyRef, tokens, len, keyTys, List.length_append, List.length_map,
    List.flatten_append, types, List.append_assoc, List.flatMap_def]
termination_by sizeOf xs + 1

private theorem keys_tokens (xs : List Argument) (closed : closedArgs xs = true) :
    Inst.toTyRefList (encodeFns xs) = FnTy.toTyRefList 0 (fnParts xs) ∧
    (encodeFns xs).length = (fnParts xs).length := by
  cases xs with
  | nil => simp [encodeFns, fnParts, Inst.toTyRefList, FnTy.toTyRefList]
  | cons a xs =>
    rw [closedArgs, Bool.and_eq_true] at closed
    obtain ⟨tail, len⟩ := keys_tokens xs closed.2
    cases a with
    | fnParam => cases closed.1
    | function r ys =>
      have head := key_tokens r ys closed.1
      simp [encodeFns, fnParts, fnPart, Inst.toTyRefList, FnTy.toTyRefList, tail, len, head]
    | _ => simp [encodeFns, fnParts, fnPart, tail, len]
termination_by sizeOf xs
end

theorem key_mem {t : Ty} (h : t ∈ typeParts xs) : t ∈ keyTypes xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [typeParts, List.mem_append] at h
    rw [keyTypes, List.mem_append]
    rcases h with ha | hx
    · left
      cases a <;> first | exact ha | cases ha
    · exact .inr (ih hx)

mutual
/-- `Applied` for the types a key holds covers the function arguments. -/
private theorem function_applied (a : Argument) (h : ∀ t ∈ keyType a, Applied inv t) :
    ∀ g ∈ (fnPart a).toList, AppliedFn inv g := by
  cases a with
  | function r xs =>
    intro g hg
    change g ∈ [FnTy.fn r (typeParts xs) (constants xs) (fnParts xs)] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact applied_fn.mpr ⟨fun t ht => h t (key_mem ht), functions_applied xs h⟩
  | fnParam =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    trivial
  | _ => intro g hg; cases hg

theorem functions_applied (xs : List Argument) (h : ∀ t ∈ keyTypes xs, Applied inv t) :
    ∀ g ∈ fnParts xs, AppliedFn inv g := by
  cases xs with
  | nil => intro g hg; cases hg
  | cons a xs =>
    intro g hg
    rw [keyTypes] at h
    rw [fnParts, List.mem_append] at hg
    exact hg.elim (function_applied a (fun t ht => h t (List.mem_append_left _ ht)) g)
      (functions_applied xs (fun t ht => h t (List.mem_append_right _ ht)) g)
end

theorem functions_readback (decls : Declarations inv) (closed : closedArgs xs = true)
    (applied : ∀ t ∈ keyTypes xs, Applied inv t) :
    instanceFns inv (encodeFns xs) = some (fnParts xs) := by
  unfold instanceFns
  induction xs with
  | nil => simp [encodeFns, fnParts]
  | cons a xs ih =>
    have shut := closed
    rw [closedArgs, Bool.and_eq_true] at shut
    have tail := ih shut.2 (fun t ht => applied t (by rw [keyTypes]; exact List.mem_append_right _ ht))
    cases a with
    | fnParam => cases shut.1
    | function r ys =>
      have mem : FnTy.fn r (typeParts ys) (constants ys) (fnParts ys) ∈
          fnParts (.function r ys :: xs) := by simp [fnParts, fnPart]
      have read := functionReads decls (functions_applied _ applied _ mem)
        (functions_scoped _ closed _ mem) [] 0
      rw [← key_tokens r ys shut.1, List.append_nil, Nat.add_zero] at read
      rw [encodeFns, List.mapM_cons, read, tail]
      simp [readWhole, fnParts, fnPart]
    | _ => simpa [encodeFns, fnParts, fnPart] using tail

/-! ## Reconstruction from the three columns -/

mutual
/-- The three columns of a list determine it once the kinds are known. -/
theorem from_columns (xs ys : List Argument) (order : sameKinds xs ys = true)
    (types : typeParts xs = typeParts ys) (consts : constants xs = constants ys)
    (fns : fnParts xs = fnParts ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> first | rfl | cases order
  | cons a xs =>
    cases ys with
    | nil => cases order
    | cons b ys =>
      rw [sameKinds, Bool.and_eq_true] at order
      have kind := sameKind_kind order.1
      have cc (x : Argument) (zs : List Argument) :
          constants (x :: zs) = constants [x] ++ constants zs := by cases x <;> rfl
      rw [typeParts, typeParts] at types
      rw [cc, cc b] at consts
      rw [fnParts, fnParts] at fns
      obtain ⟨ta, tx⟩ := splitParts types (by
        cases a <;> cases b <;> first | rfl | cases kind)
      obtain ⟨ca, cx⟩ := splitParts consts (by
        cases a <;> cases b <;> first | rfl | cases kind)
      obtain ⟨fa, fx⟩ := splitParts fns (by
        cases a <;> cases b <;> first | rfl | cases kind)
      rw [from_head a b order.1 ta ca fa, from_columns xs ys order.2 tx cx fx]
termination_by sizeOf xs

private theorem from_head (a b : Argument) (order : sameKind a b = true)
    (types : (typePart a).toList = (typePart b).toList) (consts : constants [a] = constants [b])
    (fns : (fnPart a).toList = (fnPart b).toList) : a = b := by
  have kind := sameKind_kind order
  cases a <;> cases b <;> simp [Argument.kind] at kind <;>
    simp [typePart, fnPart, constants] at types consts fns <;> try rfl
  all_goals try solve | subst_vars; rfl | obtain ⟨rfl, rfl⟩ := types; rfl
  · rename_i d as' e bs
    obtain ⟨rfl, ts, cs, fas, fs⟩ := types
    have len : as'.length = bs.length := by
      rw [argument_columns as', argument_columns bs, ts, fs, show constants as' = constants bs from cs]
    have inside : sameKinds as' bs = true := by simpa [sameKind, len] using order
    rw [from_columns as' bs inside ts cs fas fs]
  · rename_i r as' q bs
    obtain ⟨rfl, ts, cs, fas, fs⟩ := fns
    have len : as'.length = bs.length := by
      rw [argument_columns as', argument_columns bs, ts, fs, show constants as' = constants bs from cs]
    have inside : sameKinds as' bs = true := by simpa [sameKind, len] using order
    rw [from_columns as' bs inside ts cs fas fs]
termination_by sizeOf a
end

theorem encoding_identity (decls : Declarations inv) (i j : Instance)
    (order : sameKinds i.args j.args = true)
    (ci : closedArgs i.args = true) (cj : closedArgs j.args = true)
    (ai : ∀ t ∈ keyTypes i.args, Applied inv t)
    (aj : ∀ t ∈ keyTypes j.args, Applied inv t) :
    encoding.pack i = encoding.pack j ↔ i = j := by
  constructor
  · intro same
    obtain ⟨f, xs⟩ := i
    obtain ⟨g, ys⟩ := j
    simp only [encoding, Inst.mk.injEq] at same
    obtain ⟨rfl, keys, fns⟩ := same
    have count : (typeParts xs).length = (typeParts ys).length := by
      rw [(argument_counts xs).1, (argument_counts ys).1, sameKinds_map order]
    have left := key_readback decls ci (fun t h => ai t (key_mem h))
    rw [count, keys, key_readback decls cj (fun t h => aj t (key_mem h))] at left
    obtain ⟨ts, cs, fas⟩ := Prod.mk.inj (Option.some.inj left.symm)
    have more := functions_readback decls ci ai
    rw [fns, functions_readback decls cj aj] at more
    rw [from_columns xs ys order ts cs fas (Option.some.inj more.symm)]
  · rintro rfl
    rfl

end Kernel.L3
