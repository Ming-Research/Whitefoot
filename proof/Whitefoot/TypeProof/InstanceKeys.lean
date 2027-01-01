module

import all Init.ShareCommon
public import Whitefoot.TypeProof.ViewSources

/-! # No instance of an accepted program has a run for a type argument

TYPE-8 places a run below `&` alone, and FN-2 puts a type argument where its
parameter stands. So the key of an instance names no run, and neither does the
key of an instance that it calls: a call's own arguments come from a list that
holds no run, and the caller's arguments take the places of its parameters.
-/

@[expose] public section


namespace Kernel.L3.InstanceKeys

open Modules (Params Inst TyRef FnArg ActualMemo substTy substTok fnActual fnActualsWith fnActuals)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select} {u : Modules.BoundUnit}
  {inv : Inventory} {i j : Inst}

/-! ## The first token of a type -/

/-- The tokens of a type argument that is no run. -/
def plain : TyRef → Bool
  | [] => false
  | .head s _ :: _ => !(s == "[]" || s == "Run")
  | _ => true

theorem plain_append {x : TyRef} (h : plain x = true) (y : TyRef) : plain (x ++ y) = true := by
  cases x with
  | nil => cases h
  | cons tok rest => cases tok <;> first | exact h | rfl

private theorem prim_no_run {s : String} {t : Ty} (h : primTy s = some t) : ∀ q e, t ≠ .run q e := by
  intro q e eq
  subst eq
  unfold primTy at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> cases h

/-- A type read from its tokens is a run exactly where they say so. -/
theorem read_plain {nt n : Nat} {r tail : TyRef} {t : Ty} (h : Ty.ofTyRef inv nt n r = some (t, tail)) :
    plain r = true ↔ ∀ q e, t ≠ .run q e := by
  cases n with
  | zero =>
    rw [Ty.ofTyRef] at h
    cases h
  | succ n =>
    cases r with
    | nil =>
      rw [Ty.ofTyRef] at h
      cases h
    | cons tok rest =>
      rw [Ty.ofTyRef.eq_def] at h
      dsimp only at h
      cases tok with
      | param k =>
        cases h
        exact ⟨fun _ _ _ e => (by cases e), fun _ => rfl⟩
      | const k =>
        cases h
        exact ⟨fun _ _ _ e => (by cases e), fun _ => rfl⟩
      | constTerm | fnParam | fn =>
        dsimp only at h
        cases h
      | head s a =>
        dsimp only at h
        split at h
        · rename_i v prim
          cases h
          refine ⟨fun _ => prim_no_run prim, fun _ => ?_⟩
          have slice : s ≠ "[]" := by
            rintro rfl
            rw [show primTy "[]" = none by rfl] at prim
            cases prim
          have paged : s ≠ "Run" := by
            rintro rfl
            rw [show primTy "Run" = none by rfl] at prim
            cases prim
          simp [plain, slice, paged]
        · split at h
          · rename_i run
            obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
            cases eq
            refine ⟨fun no => ?_, fun no => absurd rfl (no _ _)⟩
            exact absurd ((congrArg Bool.not run).symm.trans no) (by decide)
          · rename_i other
            split at h
            · cases h
            · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
              cases eq
              refine ⟨fun _ _ _ e => (by cases e), fun _ => ?_⟩
              exact congrArg Bool.not (Bool.eq_false_iff.mpr other)

theorem constant_plain (nt : Nat) (c : CArg) : plain (c.toTyRef nt) = true := by
  cases c <;> simp [CArg.toTyRef, plain]

/-- Where the parameters start changes no head. -/
private theorem plain_offset (a b : Nat) (t : Ty) : plain (t.toTyRef a) = plain (t.toTyRef b) := by
  cases t <;> simp [Ty.toTyRef, plain]

/-- An argument of a list is no run, so its tokens name none. -/
theorem argument_plain (decls : Declarations inv) {a : Argument} {t : Ty} {nt nc : Nat}
    (part : typePart a = some t) (applied : Applied inv t) (inScope : Scoped nt nc t) (k : Nat) :
    plain (t.toTyRef k) = true := by
  rw [plain_offset k nt]
  have back := constReadback.2.1 inv nt nc t [] 0 decls applied inScope
  simp only [List.append_nil] at back
  refine (read_plain back).mpr fun q e eq => ?_
  subst eq
  cases a <;> simp [typePart] at part

/-! ## Instances whose keys name no run -/

/-- Neither the instance nor a function argument of it, at any depth, has a run
for a type argument. -/
inductive Clean : Inst → Prop where
  | mk {r : Modules.DeclRef} {tys : List TyRef} {fns : List Inst} :
      (∀ x ∈ tys, plain x = true) → (∀ k ∈ fns, Clean k) → Clean ⟨r, tys, fns⟩

theorem Clean.tys (h : Clean i) : ∀ x ∈ i.tys, plain x = true := by
  cases h
  assumption

theorem Clean.fns (h : Clean i) : ∀ k ∈ i.fns, Clean k := by
  cases h
  assumption

theorem root_clean (r : Modules.DeclRef) : Clean ⟨r, [], []⟩ := .mk (by simp) (by simp)

/-- The same of an argument a call writes. -/
inductive CleanArg : FnArg → Prop where
  | formal (k : Nat) : CleanArg (.formal k)
  | ref {r : Modules.DeclRef} {tys : List TyRef} {fns : List FnArg} :
      (∀ x ∈ tys, plain x = true) → (∀ a ∈ fns, CleanArg a) → CleanArg (.ref r tys fns)

private theorem token_plain (h : Clean i) (tok : Modules.TyTok) (rest : TyRef) {below : TyRef}
    (own : plain (tok :: below) = true) : plain (substTok i tok rest) = true := by
  cases tok with
  | param k =>
    change plain (i.tys[k]?.getD [.param k] ++ rest) = true
    cases found : i.tys[k]? with
    | none => rfl
    | some x => exact plain_append (h.tys x (List.mem_of_getElem? found)) rest
  | fnParam k =>
    change plain ((i.fns[k]?.map Inst.toTyRef).getD [.fnParam k] ++ rest) = true
    cases found : i.fns[k]? with
    | none => rfl
    | some x =>
      obtain ⟨r, tys, fns⟩ := x
      simp [Inst.toTyRef, plain]
  | constTerm op n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | succ => rfl
        | zero =>
          change plain ((Modules.foldOperands op rest).getD (.constTerm op 2 :: rest)) = true
          cases folded : Modules.foldOperands op rest with
          | none => rfl
          | some x =>
            unfold Modules.foldOperands at folded
            split at folded
            · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp folded
              rfl
            · cases folded
  | _ => exact own

/-- Substituting an instance's arguments puts no run at the head of a type. -/
theorem substituted (h : Clean i) {t : TyRef} (own : plain t = true) : plain (substTy i t) = true := by
  cases t with
  | nil => cases own
  | cons tok rest => exact token_plain h tok (substTy i rest) own

/-! ### The function arguments of a call -/

private theorem bind_run {S α β : Type} {op : StateM S α} {memo out : S} {x : α} (eq : op.run memo = (x, out))
    (k : α → StateM S β) : (op >>= k).run memo = (k x).run out := by
  change (k (op.run memo).1).run (op.run memo).2 = _
  rw [eq]

private theorem read_first {S α : Type} (k : S → StateM S α) (memo : S) :
    ((get : StateM S S) >>= k).run memo = (k memo).run memo := rfl

private def Known (memo : ActualMemo) : Prop := ∀ a k, memo.lookup a = some k → Clean k

private theorem actuals_hit {a : FnArg} {as : List FnArg} {memo : ActualMemo} {k : Inst}
    (hit : memo.lookup a = some k) :
    (fnActualsWith i (a :: as)).run memo =
      (k :: ((fnActualsWith i as).run memo).1, ((fnActualsWith i as).run memo).2) := by
  rw [fnActualsWith, read_first, hit]
  rfl

private theorem actuals_none {a : FnArg} {as : List FnArg} {memo out : ActualMemo}
    (miss : memo.lookup a = none) (made : (fnActual i a).run memo = (none, out)) :
    (fnActualsWith i (a :: as)).run memo = (fnActualsWith i as).run out := by
  rw [fnActualsWith, read_first, miss]
  exact bind_run made _

private theorem actuals_some {a : FnArg} {as : List FnArg} {memo out : ActualMemo} {k : Inst}
    (miss : memo.lookup a = none) (made : (fnActual i a).run memo = (some k, out)) :
    (fnActualsWith i (a :: as)).run memo =
      (k :: ((fnActualsWith i as).run ((a, k) :: out)).1, ((fnActualsWith i as).run ((a, k) :: out)).2) := by
  rw [fnActualsWith, read_first, miss]
  exact (bind_run made _).trans rfl

private theorem known_add {memo : ActualMemo} (known : Known memo) {a : FnArg} {k : Inst} (clean : Clean k) :
    Known ((a, k) :: memo) := by
  intro b l found
  rw [List.lookup_cons] at found
  split at found
  · cases found
    exact clean
  · exact known b l found

mutual
private theorem actual_clean (h : Clean i) (a : FnArg) (own : CleanArg a) (memo : ActualMemo) (known : Known memo) :
    (∀ k, ((fnActual i a).run memo).1 = some k → Clean k) ∧ Known ((fnActual i a).run memo).2 := by
  cases a with
  | formal k =>
    rw [fnActual]
    refine ⟨fun l found => ?_, known⟩
    have found : i.fns[k]? = some l := found
    exact h.fns l (List.mem_of_getElem? found)
  | ref r tys fns =>
    cases own with
    | ref types below =>
      obtain ⟨made, kept⟩ := actuals_clean h fns below memo known
      have out : (fnActual i (.ref r tys fns)).run memo =
          (some ⟨r, tys.map (substTy i), ((fnActualsWith i fns).run memo).1⟩, ((fnActualsWith i fns).run memo).2) := by
        rw [fnActual]
        rfl
      rw [out]
      refine ⟨fun l found => ?_, kept⟩
      cases found
      refine .mk (fun x hx => ?_) made
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact substituted h (types y hy)
termination_by sizeOf a

private theorem actuals_clean (h : Clean i) (as : List FnArg) (own : ∀ a ∈ as, CleanArg a) (memo : ActualMemo)
    (known : Known memo) :
    (∀ k ∈ ((fnActualsWith i as).run memo).1, Clean k) ∧ Known ((fnActualsWith i as).run memo).2 := by
  cases as with
  | nil =>
    rw [fnActualsWith]
    exact ⟨fun _ no => absurd no List.not_mem_nil, known⟩
  | cons a as =>
    have rest := fun b hb => own b (List.mem_cons_of_mem _ hb)
    cases hit : memo.lookup a with
    | some k =>
      obtain ⟨made, kept⟩ := actuals_clean h as rest memo known
      rw [actuals_hit hit]
      exact ⟨List.forall_mem_cons.mpr ⟨known a k hit, made⟩, kept⟩
    | none =>
      obtain ⟨one, kept⟩ := actual_clean h a (own a List.mem_cons_self) memo known
      cases result : (fnActual i a).run memo with
      | mk v out =>
        rw [result] at one kept
        cases v with
        | none =>
          rw [actuals_none hit result]
          exact actuals_clean h as rest out kept
        | some k =>
          have clean := one k rfl
          obtain ⟨made, more⟩ := actuals_clean h as rest _ (known_add kept clean)
          rw [actuals_some hit result]
          exact ⟨List.forall_mem_cons.mpr ⟨clean, made⟩, more⟩
termination_by sizeOf as
end

theorem actuals (h : Clean i) {fs : List FnArg} (own : ∀ a ∈ fs, CleanArg a) : ∀ k ∈ fnActuals i fs, Clean k := by
  change ∀ k ∈ ((fnActualsWith i fs).run []).1, Clean k
  exact (actuals_clean h fs own [] (fun _ _ no => by simp at no)).1

/-! ## The instances a clean one calls -/

/-- Each type part below a list names no run. -/
private def Parts (xs : List Argument) : Prop :=
  ∀ a ∈ xs, ∀ b, Subterm a b → ∀ t, typePart b = some t → ∀ k, plain (t.toTyRef k) = true

private theorem types_clean {xs : List Argument} (h : Parts xs) (nt : Nat) :
    ∀ x ∈ ViewProof.argumentRefs nt xs, plain x = true := by
  intro x hx
  rcases List.mem_append.mp hx with types | consts
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp types
    obtain ⟨a, ha, part⟩ := PartTypes.mem_typeParts ht
    exact h a ha a (.self _) t part nt
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp consts
    exact constant_plain nt c

private theorem functions_clean (nt : Nat) (xs : List Argument) (h : Parts xs) :
    ∀ g ∈ ViewProof.functionRefs nt xs, CleanArg g := by
  cases xs with
  | nil =>
    rw [ViewProof.functionRefs]
    exact fun _ no => absurd no List.not_mem_nil
  | cons a xs =>
    have rest := functions_clean nt xs fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases kind : a.kind = .fn
    · cases a with
      | fnParam k =>
        rw [ViewProof.functionRefs]
        exact List.forall_mem_cons.mpr ⟨.formal k, rest⟩
      | function r ys =>
        have below : Parts ys := fun b hb c sub =>
          h (.function r ys) List.mem_cons_self c (.function _ _ b c hb sub)
        rw [ViewProof.functionRefs]
        exact List.forall_mem_cons.mpr ⟨.ref (types_clean below nt) (functions_clean nt ys below), rest⟩
      | _ => cases kind
    · rw [(ViewProof.skip_head nt a kind xs).1]
      exact rest
termination_by sizeOf xs

/-- What a module's verdict gives of its calls holds wherever the call stands, so no
entry is named here. -/
theorem called (passed : ModulesPass pr l3 sel p u) (h : Clean i)
    (calls : j ∈ Modules.succsOf pr (p.typed pr l3) i) : Clean j := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  have applications : UnitApplications pr l3 p := fun m hm f d hd =>
    (expandedArguments.1 pr l3 p m hm ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).1).2 f d hd
  have facts : ViewProof.UnitFacts pr l3 p v :=
    ⟨bound, passed.source, ViewProof.arguments_pass passed, applications⟩
  have decls := (ViewProof.formed_of passed applications).declarations
  obtain ⟨site, calls⟩ := mem_succsOf.mp calls
  unfold Modules.callsOf at calls
  cases defined : Modules.definitionOf (p.typed pr l3) i.fn with
  | none =>
    rw [defined] at calls
    exact absurd calls List.not_mem_nil
  | some body =>
    obtain ⟨m, f, d⟩ := body
    rw [defined] at calls
    obtain ⟨view, inCalls, step⟩ := List.mem_filterMap.mp calls
    have record : f ∈ p.recordsOf m ∧ d ∈ ((p.typed pr l3).view f).decls := by
      cases key : i.fn with
      | prel =>
        rw [key] at defined
        cases defined
      | decl n name =>
        rw [key] at defined
        obtain ⟨rfl, hf, hd, _⟩ := definitionRecord defined
        exact ⟨(List.mem_filter.mp hf).1, hd⟩
    obtain ⟨home, w, hw, kind, k, call, written, callee⟩ :=
      ViewProof.typed_call passed.source record.1 record.2 inCalls
    have mem : (f, w) ∈ moduleDecls p m :=
      List.mem_flatMap.mpr ⟨f, record.1, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
    have scope : ScopeOf pr l3 p (.decl m w.name) (NameScope.of pr l3 p m f w) :=
      ⟨m, home, f, w, mem, .inl kind, rfl, rfl⟩
    have reading := RootValues.readingOf passed facts.arguments applications home mem
    have templates := ViewProof.templates_of passed.source facts.arguments scope written reading.checked
      (ViewProof.reads_call passed (ViewProof.scope_in scope) reading written _)
    obtain ⟨a, target, template⟩ := templates.2 view.callee callee fun op ty eq => by
      rw [Modules.stepOf, eq] at step
      have step : some (Modules.CallStep.op op ty view.site) = some (.inst j site) := step
      cases step
    have use : Call (NameScope.of pr l3 p m f w) call.site a := ⟨k, call, written, rfl, target⟩
    have parts := ViewProof.checked_use facts (ViewProof.scope_in scope) (s := call.site) (.inl use)
    unfold Modules.stepOf at step
    generalize view.callee = ce at step template
    cases template with
    | formal k =>
      obtain ⟨l, found, eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      exact h.fns _ (List.mem_of_getElem? found)
    | direct xs _ =>
      obtain ⟨r, _, eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      have clean : Parts xs := fun b hb c sub t part k => by
        obtain ⟨applied, inScope⟩ := parts c (.function _ _ b c hb sub) t part
        exact argument_plain decls part applied inScope k
      refine .mk (fun x hx => ?_) (actuals h (functions_clean _ xs clean))
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact substituted h (types_clean clean _ y hy)

/-! ## The types an instance gives its parameters -/

private theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | tail
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨w, hw, e⟩ := mapM_mem hzs y tail
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

/-- No type argument of a clean instance is a run. -/
theorem arguments_no_run (h : Clean i) {nt : Nat} {σ : List Ty} {ρ : List CArg}
    (args : instanceArgs inv nt i.tys = some (σ, ρ)) : ∀ t ∈ σ, ∀ q e, t ≠ .run q e := by
  unfold instanceArgs at args
  obtain ⟨types, made, rest⟩ := Option.bind_eq_some_iff.mp args
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp rest
  cases eq
  intro t ht
  obtain ⟨r, hr, whole⟩ := mapM_mem made t ht
  have whole : readWhole (Ty.ofTyRef inv 0 (r.length + 1) r) = some t := whole
  have own := h.tys r (List.mem_of_mem_take hr)
  cases read : Ty.ofTyRef inv 0 (r.length + 1) r with
  | none =>
    rw [read] at whole
    cases whole
  | some x =>
    obtain ⟨v, tail⟩ := x
    rw [read] at whole
    have same : v = t := by
      cases tail with
      | nil => exact Option.some.inj whole
      | cons => exact absurd whole (by simp [readWhole])
    subst same
    exact (read_plain read).mp own

end Kernel.L3.InstanceKeys
