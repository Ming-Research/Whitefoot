import Whitefoot.TypeProof.InputArgumentEntries
import Whitefoot.TypeProof.InputArgumentTypes
import Whitefoot.TypeProof.RootBoundary

/-! # The argument reports of a module's input: refinement (#1660)

FN-4 reads the supplied function of an entry, of a raw function actual and of
a call's function arguments. It takes the formal's signature from a kept
scope (`fnFormalSignature`, `sigMTs`), and the supplied function from the
resolved list, which names it by a `DeclRef` (`actualSignature`). A resolved
reference names a function of a kept record (`Fns`), so the inventory's
search finds the same function in both programs. The expansion functions
keep that property, by the induction `InputExpand` uses for known types. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok TyW)
open InputInventory (flatMap_congr')

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-! ## A function of a kept record -/

/-- A kept record of module `k` declares the function `n`. -/
def RetainedFn (p : Modules.Program) (m k : ModId) (n : String) : Prop :=
  ∃ f d, retained p m k f d ∧ d.name = n ∧ d.kind = .func

theorem find_fn_eq (L : Lookups pr l3 p m) {k : ModId} {n : String} (h : RetainedFn p m k n) :
    (Modules.inventory (read p m).program k).find? (fun x => x.2.name == n && x.2.kind == .func) =
      (Modules.inventory p k).find? (fun x => x.2.name == n && x.2.kind == .func) := by
  obtain ⟨f, d, ret, named, kind⟩ := h
  have e := (L.names k f d ret).2.2.2.1 kind
  rw [named] at e
  have shape : ∀ q : Modules.Program,
      (L3.inventoryScope pr l3 q k n (· == .func)).map (fun s => (s.m, s.f, s.d)) =
        ((Modules.inventory q k).find? fun x => x.2.name == n && x.2.kind == .func).map
          fun x => (k, x.1, x.2) := by
    intro q
    show (((Modules.inventory q k).find? fun x => x.2.name == n && x.2.kind == .func).bind
      fun x => some (NameScope.of pr l3 q k x.1 x.2)).map (fun s => (s.m, s.f, s.d)) = _
    cases (Modules.inventory q k).find? (fun x => x.2.name == n && x.2.kind == .func) <;> rfl
  rw [shape, shape] at e
  cases ha : (Modules.inventory (read p m).program k).find? (fun x => x.2.name == n && x.2.kind == .func) with
  | none =>
    cases hb : (Modules.inventory p k).find? (fun x => x.2.name == n && x.2.kind == .func) with
    | none => rfl
    | some y =>
      rw [ha, hb] at e
      cases e
  | some x =>
    cases hb : (Modules.inventory p k).find? (fun x => x.2.name == n && x.2.kind == .func) with
    | none =>
      rw [ha, hb] at e
      cases e
    | some y =>
      rw [ha, hb] at e
      have e' : (k, x.1, x.2) = (k, y.1, y.2) := Option.some.inj e
      have same : x = y := Prod.ext (congrArg (fun t => t.2.1) e') (congrArg (fun t => t.2.2) e')
      rw [same]

/-- The function the original inventory's search finds is kept. -/
theorem found_fn_retained {k : ModId} {n : String} (h : RetainedFn p m k n) {x : FileId × DeclView}
    (hx : (Modules.inventory p k).find? (fun x => x.2.name == n && x.2.kind == .func) = some x) :
    retained p m k x.1 x.2 := by
  obtain ⟨f, d, ret, named, kind⟩ := h
  have mem := List.mem_of_find?_eq_some hx
  have found := List.find?_some hx
  have parts := Bool.and_eq_true_iff.mp found
  have xname : x.2.name = n := eq_of_beq parts.1
  have xkind : x.2.kind = .func := by
    have t := parts.2
    cases hk : x.2.kind <;> first | rfl | (rw [hk] at t; exact absurd t (by decide))
  obtain ⟨g, e⟩ := x
  rcases ret with ⟨he, _⟩ | ⟨hi, hd⟩
  · subst he
    exact .inl ⟨rfl, inventory_decls mem⟩
  · refine .inr ⟨hi, List.mem_filter.mpr ⟨mem, ?_⟩⟩
    cases hb : p.isBundleModule k
    · have hf : Modules.isInterface f = true := by
        have t := (List.mem_filter.mp hd).2
        simpa [hb] using t
      have fmem : (f, d) ∈ moduleDecls p k := inventory_decls (List.mem_filter.mp hd).1
      have declared : ((moduleDecls p k).filter fun y =>
          Modules.isInterface y.1 && !p.isBundleModule k && y.2.kind == .func).any
            (fun y => y.2.name == e.name) = true := by
        refine List.any_eq_true.mpr ⟨(f, d), List.mem_filter.mpr ⟨fmem, ?_⟩, ?_⟩
        · simp only [hf, hb, kind]
          rfl
        · have xn : e.name = n := xname
          simp [named, xn]
      have inv : (g, e) ∈ Modules.inventory p k := mem
      unfold Modules.inventory at inv
      have kept : (Modules.isInterface g || p.isBundleModule k || e.kind != .func ||
          !(((moduleDecls p k).filter fun y =>
            Modules.isInterface y.1 && !p.isBundleModule k && y.2.kind == .func).any
              (fun y => y.2.name == e.name))) = true := (List.mem_filter.mp inv).2
      have xk : e.kind = .func := xkind
      rw [declared, hb, xk] at kept
      have iface : Modules.isInterface g = true := by
        cases hg : Modules.isInterface g with
        | true => rfl
        | false =>
          rw [hg] at kept
          exact absurd kept (by decide)
      simp [iface]
    · simp

/-! ## Signatures read in a kept scope -/

theorem sigMTs_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (ps rs : List Modules.Param) (σ : List Ty) (ρ : List CArg)
    (mem : ∀ x ∈ ps ++ rs, ∃ s, ((none : Point), x.ty, s) ∈ rawItems sc.d) :
    sigMTs (onto (read p m).program sc) ps rs σ ρ = sigMTs sc ps rs σ ρ := by
  obtain ⟨n, f, d, ret, rfl⟩ := h
  show sigMTs (NameScope.of pr l3 (read p m).program n f d) ps rs σ ρ =
    sigMTs (NameScope.of pr l3 p n f d) ps rs σ ρ
  have each : ∀ x ∈ ps ++ rs, paramMT (NameScope.of pr l3 (read p m).program n f d) x =
      paramMT (NameScope.of pr l3 p n f d) x := fun x hx => by
    obtain ⟨s, h⟩ := mem x hx
    exact paramAt P.E ret h
  unfold sigMTs
  congr 1
  · exact List.map_congr_left fun x hx => by rw [each x (List.mem_append_left _ hx)]
  · exact List.map_congr_left fun x hx => by rw [each x (List.mem_append_right _ hx)]

theorem instantiate_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (ps rs : List Modules.Param) (row : List Modules.STok) (waits : Bool) (ts : List Ty)
    (cs : List CArg) (mem : ∀ x ∈ ps ++ rs, ∃ s, ((none : Point), x.ty, s) ∈ rawItems sc.d) :
    instantiateSignature (onto (read p m).program sc) ps rs row waits ts cs =
      instantiateSignature sc ps rs row waits ts cs := by
  unfold instantiateSignature
  rw [sigMTs_onto P h ps rs ts cs mem]

/-! ## A forwarded function parameter's signature -/

/-- The signatures `fnFormalSignature` picks from, with the scope each is
read in. -/
def formalSlots (sc : NameScope) (ts : List Ty) (cs : List CArg) :
    List (NameScope × Option Modules.FnSigW × List Ty × List CArg) :=
  sc.d.header.generics.flatMap fun g =>
    if g.kind == "fn" then [(sc, g.fnSig, ts, cs)]
    else match groupScope sc g with
    | some (_, isc) =>
      if g.kind != "interface" then [] else
      let σ := (g.binders.filter Modules.isTypeId).map fun b => (Ty.param (typeParamIndex sc.d b)).subst ts cs
      let ρ := (g.binders.filter (!Modules.isTypeId ·)).map fun b => (CArg.param (constParamIndex sc.d b)).subst cs
      isc.d.members.map fun mm => (isc, some mm.sig, σ, ρ)
    | none => []

def formalSlot : NameScope × Option Modules.FnSigW × List Ty × List CArg → Option InstantiatedSignature
  | (src, some sig, σ, ρ) => some (instantiateSignature src sig.params sig.results sig.row sig.waits σ ρ)
  | (_, none, _, _) => none

theorem fnFormalSignature_shape (sc : NameScope) (k : Nat) (args : List XArg) :
    fnFormalSignature sc k args = (formalSlots sc (XArg.types args) (XArg.consts args))[k]?.bind formalSlot := by
  unfold fnFormalSignature
  change (formalSlots sc (XArg.types args) (XArg.consts args))[k]? >>= _ = _
  cases (formalSlots sc (XArg.types args) (XArg.consts args))[k]? with
  | none => rfl
  | some x =>
    obtain ⟨src, sig, σ, ρ⟩ := x
    cases sig <;> rfl

theorem formalSlots_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (ts : List Ty) (cs : List CArg) :
    formalSlots (onto (read p m).program sc) ts cs =
      (formalSlots sc ts cs).map fun x => (onto (read p m).program x.1, x.2) := by
  unfold formalSlots
  rw [onto_d, List.map_flatMap]
  refine flatMap_congr' fun g hg => ?_
  by_cases hk : (g.kind == "fn") = true
  · simp only [if_pos hk, List.map_cons, List.map_nil]
  · simp only [if_neg hk]
    rw [groupScope_onto P.L h hg]
    cases groupScope sc g with
    | none => rfl
    | some a =>
      obtain ⟨r, isc⟩ := a
      simp only [Option.map_some]
      by_cases hi : (g.kind != "interface") = true
      · simp only [if_pos hi, List.map_nil]
      · simp only [if_neg hi, onto_d, List.map_map, Function.comp_def]

/-- Each slot's scope is kept, and the parameters of its signature are raw
items of that scope's declaration. -/
theorem formalSlots_kept (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (ts : List Ty) (cs : List CArg) :
    ∀ x ∈ formalSlots sc ts cs, Kept pr l3 p m x.1 ∧ ∀ sig, x.2.1 = some sig →
      ∀ y ∈ sig.params ++ sig.results, ∃ s, ((none : Point), y.ty, s) ∈ rawItems x.1.d := by
  intro x hx
  obtain ⟨g, hg, hx'⟩ := List.mem_flatMap.mp hx
  by_cases hk : (g.kind == "fn") = true
  · rw [if_pos hk] at hx'
    obtain rfl := List.mem_singleton.mp hx'
    exact ⟨h, fun sig hs y hy => ⟨_, InputTyping.formalMem hg hs hy⟩⟩
  · rw [if_neg hk] at hx'
    cases hgs : groupScope sc g with
    | none =>
      rw [hgs] at hx'
      cases hx'
    | some a =>
      obtain ⟨r, isc⟩ := a
      rw [hgs] at hx'
      dsimp only at hx'
      split at hx'
      · cases hx'
      · obtain ⟨mm, hm, rfl⟩ := List.mem_map.mp hx'
        refine ⟨groupScope_kept P.L h hg hgs, fun sig hs y hy => ?_⟩
        cases hs
        exact ⟨_, InputTyping.memberMem hm hy⟩

theorem fnFormalSignature_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (k : Nat) (args : List XArg) :
    fnFormalSignature (onto (read p m).program sc) k args = fnFormalSignature sc k args := by
  rw [fnFormalSignature_shape, fnFormalSignature_shape, formalSlots_onto P h, List.getElem?_map]
  cases hx : (formalSlots sc (XArg.types args) (XArg.consts args))[k]? with
  | none => rfl
  | some x =>
    have facts := formalSlots_kept P h _ _ x (List.mem_of_getElem? hx)
    obtain ⟨src, osig, σ, ρ⟩ := x
    cases osig with
    | none => rfl
    | some sig =>
      simp only [Option.map_some, Option.bind_some, formalSlot]
      rw [instantiate_onto P facts.1 sig.params sig.results sig.row sig.waits σ ρ (facts.2 sig rfl)]

/-! ## A supplied function's signature -/

theorem actualSignature_decl (sc : NameScope) (k : ModId) (n : String) (args : List XArg)
    (o : Option EntryId) :
    actualSignature sc (.entry (.decl k n) args o) =
      ((Modules.inventory sc.p k).find? fun x => x.2.name == n && x.2.kind == .func).bind fun x =>
        some (instantiateSignature (NameScope.of sc.pr sc.l3 sc.p k x.1 x.2) x.2.header.params
          x.2.header.results x.2.header.row x.2.header.waits (XArg.types args) (XArg.consts args)) :=
  rfl

theorem actualSignature_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (a : XArg) (good : ∀ k n args o, a = .entry (.decl k n) args o → RetainedFn p m k n) :
    actualSignature (onto (read p m).program sc) a = actualSignature sc a := by
  cases a with
  | ty t => rfl
  | c a => rfl
  | raw q items => rfl
  | formal k => exact fnFormalSignature_onto P h k []
  | entry r args o =>
    cases r with
    | prel n => rfl
    | decl k n =>
      have ref := good k n args o rfl
      rw [actualSignature_decl, actualSignature_decl, onto_pr, onto_l3, onto_p, h.p_eq,
        find_fn_eq P.L ref]
      cases hf : (Modules.inventory p k).find? (fun x => x.2.name == n && x.2.kind == .func) with
      | none => rfl
      | some x =>
        have ret := found_fn_retained ref hf
        simp only [Option.bind_some]
        refine congrArg some ?_
        rw [h.pr_eq, h.l3_eq]
        exact instantiate_onto P (sc := NameScope.of pr l3 p k x.1 x.2) ⟨k, x.1, x.2, ret, rfl⟩
          x.2.header.params x.2.header.results x.2.header.row x.2.header.waits _ _
          (fun y hy => ⟨_, InputTyping.paramMem hy⟩)

theorem refineActual_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (site : Site) (name : String) (formal : InstantiatedSignature) (a : XArg)
    (good : ∀ k n args o, a = .entry (.decl k n) args o → RetainedFn p m k n) :
    refineActual (onto (read p m).program sc) site name formal a =
      refineActual sc site name formal a := by
  unfold refineActual
  rw [actualSignature_onto P h a good]
  rfl

/-! ## The function a function argument selects -/

theorem source_lookup {sc : NameScope} {q : Modules.Path} {pt : Point} {s : Site}
    {qualifier : List TyW} {r : DeclRef} {d : DeclView}
    (ht : fnArgTarget sc q pt s qualifier = .ok (.source r d)) :
    ∃ cls, lookup sc (fnArgUse q pt s) = .ok (.target (.decl r d) cls) := by
  unfold fnArgTarget ordinaryFnArgTarget at ht
  dsimp only at ht
  repeat' split at ht
  all_goals first
    | (cases ht; exact ⟨_, by assumption⟩)
    | cases ht

theorem fn_ref (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    {pt : Point} {s : Site} {qualifier : List TyW} {r : DeclRef} {d : DeclView}
    (ht : fnArgTarget sc q pt s qualifier = .ok (.source r d)) :
    ∀ k n, r = .decl k n → RetainedFn p m k n := by
  intro k n e
  subst e
  have sp : Supply p m := supply P.C.source P.hm
  obtain ⟨cls, hl⟩ := source_lookup ht
  have kind : d.kind = .func := RootValues.lexicalClass (u := fnArgUse q pt s) rfl rfl hl
  obtain ⟨n0, f0, d0, ret, rfl⟩ := h
  have reach : k = m ∨ k ∈ (read p m).interfaces := by
    cases hq : q.memberQualifier? with
    | none =>
      have c0 : SourceRecord.roleCovered f0 (p.view f0) (fnArgUse q none default) = true := by
        simpa only [NameScope.of, fnArgNameUse, hq] using cov
      have c : SourceRecord.roleCovered f0 (p.view f0) (fnArgUse q pt s) = true := c0
      exact P.L.reached n0 f0 d0 ret (fnArgUse q pt s) c k n d cls hl
    | some g =>
      exact found_reached_ref P.C.source P.hm sp ret (u := fnArgUse q pt s)
        (.inl (member_target_here P.C.source rfl (u := fnArgUse q pt s) hq hl)) hl
  obtain ⟨named, _, place⟩ := found_placed P.C ret hl (.inl rfl) reach
  obtain ⟨g, _, hret⟩ := source_retained named place
  exact ⟨g, d, hret, named, kind⟩

/-! ## Resolved references along the expansion -/

/-- Every ordinary function a list references is a function of a kept record. -/
def Fns (p : Modules.Program) (m : ModId) (xs : List XArg) : Prop :=
  ∀ k n args o, XArg.entry (.decl k n) args o ∈ xs → RetainedFn p m k n

theorem fns_none {xs : List XArg} (h : ∀ r args o, XArg.entry r args o ∉ xs) : Fns p m xs :=
  fun _ _ _ _ mem => absurd mem (h _ _ _)

theorem fns_nil : Fns p m [] := fns_none fun _ _ _ h => by cases h

theorem fns_append {xs ys : List XArg} (a : Fns p m xs) (b : Fns p m ys) : Fns p m (xs ++ ys) := by
  intro k n args o mem
  rcases List.mem_append.mp mem with h | h
  · exact a k n args o h
  · exact b k n args o h

theorem fns_flatten {gs : List (List XArg)} (h : ∀ g ∈ gs, Fns p m g) : Fns p m gs.flatten := by
  intro k n args o mem
  obtain ⟨g, hg, hm⟩ := List.mem_flatten.mp mem
  exact h g hg k n args o hm

theorem fns_cons {x : XArg} {xs : List XArg}
    (hx : ∀ k n args o, x = .entry (.decl k n) args o → RetainedFn p m k n) (h : Fns p m xs) :
    Fns p m (x :: xs) := by
  intro k n args o mem
  rcases List.mem_cons.mp mem with e | mem
  · exact hx k n args o e.symm
  · exact h k n args o mem

theorem fns_tail {x : XArg} {xs : List XArg} (h : Fns p m (x :: xs)) : Fns p m xs :=
  fun k n args o mem => h k n args o (List.mem_cons_of_mem _ mem)

theorem fns_app (app : List TArg) : Fns p m (app.map TArg.toXArg) := by
  refine fns_none fun r args o mem => ?_
  obtain ⟨t, _, e⟩ := List.mem_map.mp mem
  cases t <;> cases e

theorem fns_forwarded {sc : NameScope} {gi : Nat} {g : Modules.Generic} :
    Fns p m (forwardedArgs sc gi g) := by
  refine fns_none fun r args o mem => ?_
  unfold forwardedArgs at mem
  rcases List.mem_append.mp mem with a | b
  · obtain ⟨x, _, e⟩ := List.mem_map.mp a
    try dsimp only at e
    split at e <;> cases e
  · obtain ⟨⟨k, n⟩, _, e⟩ := List.mem_filterMap.mp b
    try dsimp only at e
    split at e <;> cases e

theorem fns_mark (r : DeclRef) {es : List XArg} (h : Fns p m es) : Fns p m (markEntries r es) := by
  intro k n args o mem
  unfold markEntries at mem
  obtain ⟨⟨j, x⟩, hx, e⟩ := List.mem_map.mp mem
  have hx' : x ∈ es := (List.of_mem_zip hx).2
  cases x with
  | entry f args' o' =>
    cases o' <;> first
      | (cases e; exact h _ _ _ _ hx')
      | (simp at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact h _ _ _ _ hx')
  | _ => first | cases e | simp at e

/-- A binding's published list keeps the references kept where the binding is
read in a retained scope. -/
def MemoFns (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (memo : BindingMemo) : Prop :=
  ∀ r b xs, (BindingKey.mk r b, some xs) ∈ memo → GoodKey pr l3 p m r b → Fns p m xs

/-- A computation keeps `MemoFns` and gives a result satisfying `R`. -/
def RKeeps (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) {α : Type}
    (x : StateM BindingMemo α) (R : α → Prop) : Prop :=
  ∀ memo, MemoFns pr l3 p m memo → MemoFns pr l3 p m (x.run memo).2 ∧ R (x.run memo).1

theorem rk_pure {α : Type} {a : α} {R : α → Prop} (h : R a) : RKeeps pr l3 p m (pure a) R :=
  fun _ hm => ⟨hm, h⟩

theorem rk_bind {α β : Type} {x : StateM BindingMemo α} {f : α → StateM BindingMemo β}
    {S : α → Prop} {R : β → Prop} (hx : RKeeps pr l3 p m x S) (hf : ∀ a, S a → RKeeps pr l3 p m (f a) R) :
    RKeeps pr l3 p m (x >>= f) R := by
  intro memo hm
  have h1 := hx memo hm
  exact hf _ h1.2 _ h1.1

theorem rk_weaken {α : Type} {x : StateM BindingMemo α} {S R : α → Prop} (hx : RKeeps pr l3 p m x S)
    (h : ∀ a, S a → R a) : RKeeps pr l3 p m x R := fun memo hm =>
  let h1 := hx memo hm
  ⟨h1.1, h _ h1.2⟩

theorem rk_get : RKeeps pr l3 p m (get : StateM BindingMemo BindingMemo) (MemoFns pr l3 p m) :=
  fun _ h => ⟨h, h⟩

theorem rk_mapM {β γ : Type} {f : β → StateM BindingMemo γ} {R : β → γ → Prop} :
    ∀ ts : List β, (∀ t ∈ ts, RKeeps pr l3 p m (f t) (R t)) →
      RKeeps pr l3 p m (ts.mapM f) (fun rs => ∀ r ∈ rs, ∃ t ∈ ts, R t r)
  | [], _ => by
    rw [List.mapM_nil]
    exact rk_pure fun _ hr => nomatch hr
  | t :: ts, h => by
    rw [List.mapM_cons]
    refine rk_bind (h t List.mem_cons_self) fun r hr => ?_
    refine rk_bind (rk_mapM ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) fun rs hrs => ?_
    refine rk_pure fun r' hr' => ?_
    rcases List.mem_cons.mp hr' with e | e
    · subst e
      exact ⟨t, List.mem_cons_self, hr⟩
    · obtain ⟨t', ht', h'⟩ := hrs r' e
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

def FnBinds (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (r : DeclRef)
    (b : DeclView) (res : Option (List XArg)) : Prop :=
  GoodKey pr l3 p m r b → ∀ xs, res = some xs → Fns p m xs

theorem rk_read {r : DeclRef} {b : DeclView} {read : Unit → StateM BindingMemo (Option (List XArg))}
    (h : RKeeps pr l3 p m (read ()) (FnBinds pr l3 p m r b)) :
    RKeeps pr l3 p m (readBinding ⟨r, b⟩ read) (FnBinds pr l3 p m r b) := by
  intro memo hm
  have start : (get : StateM BindingMemo BindingMemo).run memo = (memo, memo) := rfl
  cases hl : memo.lookup ⟨r, b⟩ with
  | some res =>
    have e : (readBinding ⟨r, b⟩ read).run memo = (res, memo) := by
      rw [readBinding, ExpansionMemo.run_bind start]
      simp only [hl]
      rfl
    rw [e]
    refine ⟨hm, fun good xs hx => ?_⟩
    subst hx
    exact hm r b xs (lookup_eq_mem hl) good
  | none =>
    let memo1 : BindingMemo := (⟨r, b⟩, none) :: memo
    have e : (readBinding ⟨r, b⟩ read).run memo =
        (((read ()).run memo1).1, (⟨r, b⟩, ((read ()).run memo1).1) :: ((read ()).run memo1).2) := by
      rw [readBinding, ExpansionMemo.run_bind start]
      simp only [hl]
      rfl
    rw [e]
    have hm1 : MemoFns pr l3 p m memo1 := by
      intro r' b' xs mem good
      rcases List.mem_cons.mp mem with e | e
      · cases e
      · exact hm r' b' xs e good
    obtain ⟨hm2, res⟩ := h memo1 hm1
    refine ⟨?_, res⟩
    intro r' b' xs mem good
    rcases List.mem_cons.mp mem with e | e
    · obtain ⟨ke, ve⟩ := Prod.mk.inj e
      cases ke
      exact res good xs ve.symm
    · exact hm2 r' b' xs e good

def RBA (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ r b, RKeeps pr l3 p m (bindingArgsAt n sc r b) (FnBinds pr l3 p m r b)

def FnItem (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (sc : NameScope)
    (t : TyW) (res : Except (Option Modules.Rejection) (List XArg)) : Prop :=
  Good pr l3 p m sc → (∀ tok ∈ t, Covered sc tok) → ∀ xs, res = .ok xs → Fns p m xs

def REI (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site t,
    RKeeps pr l3 p m (expandItemAt n sc pt site t) (FnItem pr l3 p m sc t)

def FnList (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (sc : NameScope)
    (items : List TyW) (res : Option (List XArg) × List Modules.Rejection) : Prop :=
  Good pr l3 p m sc → (∀ t ∈ items, ∀ tok ∈ t, Covered sc tok) → ∀ xs, res.1 = some xs → Fns p m xs

def REA (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site items,
    RKeeps pr l3 p m (expandArgsAt n sc pt site items) (FnList pr l3 p m sc items)

def FnResolved (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (sc : NameScope)
    (xs : List XArg) (res : Option (List XArg)) : Prop :=
  Good pr l3 p m sc → RawCov sc xs → Fns p m xs → ∀ ys, res = some ys → Fns p m ys

def RRF (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site fuel xs,
    RKeeps pr l3 p m (resolveFnsAt n sc pt site fuel xs) (FnResolved pr l3 p m sc xs)

theorem item_fns (P : Prem pr l3 p m u0) {n : Nat} (ba : RBA pr l3 p m n) : REI pr l3 p m n := by
  intro sc hb pt site t
  unfold expandItemAt
  try dsimp only
  split
  · exact rk_pure fun _ _ xs hx => by
      obtain ⟨a, _, rfl⟩ := map_ok hx
      exact fns_none fun _ _ _ h => by simp at h
  · split
    · split
      · split
        · exact rk_pure fun _ _ xs hx => by cases hx
        · exact rk_pure fun _ _ xs hx => by
            cases hx
            exact fns_none fun _ _ _ h => by simp at h
      · split
        · exact rk_pure fun _ _ xs hx => by
            cases hx
            exact fns_none fun _ _ _ h => by simp at h
        · exact rk_pure fun _ _ xs hx => by cases hx
    · exact rk_pure fun _ _ xs hx => by cases hx
  · split
    · rename_i r b hg
      split
      · exact rk_pure fun _ _ xs hx => by cases hx
      · refine rk_bind (ba sc hb r b) fun res hres => ?_
        split
        · refine rk_pure fun G cov ys hy => ?_
          cases hy
          refine hres ?_ _ (by first | rfl | assumption)
          intro src hs
          rw [← scope_eq hb] at hs
          exact bind_good P.C P.L G (cov _ List.mem_cons_self) hg hs
        · exact rk_pure fun _ _ xs hx => by cases hx
    · split
      · split
        · exact rk_pure fun _ _ xs hx => by
            cases hx
            exact fns_forwarded
        · exact rk_pure fun _ _ xs hx => by cases hx
      · exact rk_pure fun _ _ xs hx => by cases hx
    · refine rk_pure fun _ _ xs hx => ?_
      obtain ⟨a, _, rfl⟩ := map_ok hx
      exact fns_none fun _ _ _ h => by simp at h
  · refine rk_pure fun _ _ xs hx => ?_
    obtain ⟨a, _, rfl⟩ := map_ok hx
    exact fns_none fun _ _ _ h => by simp at h

theorem list_fns {n : Nat} (ei : REI pr l3 p m n) : REA pr l3 p m n := by
  intro sc hb pt site items
  unfold expandArgsAt
  refine rk_bind (rk_mapM (R := FnItem pr l3 p m sc) items fun t _ => ei sc hb pt site t) fun rs hrs => ?_
  refine rk_pure fun G cov xs hx => ?_
  obtain ⟨gs, hgs, rfl⟩ := option_map_some hx
  refine fns_flatten fun g hg => ?_
  obtain ⟨t, ht, ok⟩ := hrs _ (mapM_toOption hgs g hg)
  exact ok G (cov t ht) g rfl

theorem rk_keep {sc : NameScope} {x : XArg} {rest : List XArg}
    {k : StateM BindingMemo (Option (List XArg))} (ih : RKeeps pr l3 p m k (FnResolved pr l3 p m sc rest)) :
    RKeeps pr l3 p m (k >>= fun more => pure (more.map (x :: ·))) (FnResolved pr l3 p m sc (x :: rest)) := by
  refine rk_bind ih fun more hm => rk_pure fun G cov kn ys hy => ?_
  obtain ⟨zs, hz, rfl⟩ := option_map_some hy
  have rest_cov : RawCov sc rest := fun q items h => cov q items (List.mem_cons_of_mem _ h)
  exact fns_cons (fun k n args o e => kn k n args o (e ▸ List.mem_cons_self))
    (hm G rest_cov (fns_tail kn) zs hz)

theorem rk_raw_tail {sc : NameScope} {q : Modules.Path} {items : List Modules.TyW} {rest : List XArg}
    {a : XArg} {more : List XArg} (hmore : FnResolved pr l3 p m sc rest (some more))
    (ha : Good pr l3 p m sc → RawCov sc (.raw q items :: rest) →
      ∀ k n args o, a = .entry (.decl k n) args o → RetainedFn p m k n) :
    FnResolved pr l3 p m sc (.raw q items :: rest) (some (a :: more)) := by
  intro G cov kn ys hy
  cases hy
  have rest_cov : RawCov sc rest := fun q' items' h => cov q' items' (List.mem_cons_of_mem _ h)
  exact fns_cons (ha G cov) (hmore G rest_cov (fns_tail kn) more rfl)

theorem resolve_fns (P : Prem pr l3 p m u0) {n : Nat} (ba : RBA pr l3 p m n) (ea : REA pr l3 p m n) :
    RRF pr l3 p m n := by
  intro sc hb pt site fuel
  induction fuel with
  | zero =>
    intro xs
    induction xs with
    | nil =>
      simp only [resolveFnsAt]
      exact rk_pure fun _ _ _ ys hy => by cases hy; exact fns_nil
    | cons x rest ih =>
      cases x with
      | raw q items =>
        simp only [resolveFnsAt]
        exact rk_pure fun _ _ _ ys hy => by cases hy
      | _ =>
        simp only [resolveFnsAt]
        exact rk_keep ih
  | succ f ihf =>
    intro xs
    induction xs with
    | nil =>
      simp only [resolveFnsAt]
      exact rk_pure fun _ _ _ ys hy => by cases hy; exact fns_nil
    | cons x rest ih =>
      cases x with
      | raw q items =>
        simp only [resolveFnsAt]
        split
        · rename_i target ht
          split
          · exact rk_pure fun _ _ _ ys hy => by cases hy
          · cases target with
            | member r b j =>
              dsimp only
              refine rk_bind (ba sc hb r b) fun res hres => ?_
              cases res with
              | none => exact rk_pure fun _ _ _ ys hy => by cases hy
              | some xs =>
                refine rk_bind (rk_pure (R := fun a => a = bindingMemberArg b j xs) rfl)
                  fun arg harg => ?_
                cases arg with
                | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                | some a =>
                  refine rk_bind ih fun more hmore => ?_
                  cases more with
                  | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                  | some more =>
                    refine rk_pure (rk_raw_tail hmore fun G cov k n args o e => ?_)
                    have good := member_good P.C P.L G ht (cov q items List.mem_cons_self)
                    exact hres good xs rfl k n args o (e ▸ member_mem harg.symm)
            | formal k =>
              dsimp only
              refine rk_bind (rk_pure (R := fun a => a = some (XArg.formal k)) rfl) fun arg harg => ?_
              subst harg
              refine rk_bind ih fun more hmore => ?_
              cases more with
              | none => exact rk_pure fun _ _ _ ys hy => by cases hy
              | some more => exact rk_pure (rk_raw_tail hmore fun _ _ _ _ _ _ e => by cases e)
            | source r' d' =>
              simp only [FnArgTarget.ordinaryRef]
              refine rk_bind (ea sc hb pt site items) fun out _ => ?_
              obtain ⟨o, rs⟩ := out
              cases o with
              | none => exact rk_pure fun _ _ _ ys hy => by cases hy
              | some xs =>
                refine rk_bind (ihf xs) fun res _ => ?_
                cases res with
                | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                | some args =>
                  refine rk_bind (rk_pure (R := fun a => a = some (XArg.entry r' args none)) rfl)
                    fun arg harg => ?_
                  subst harg
                  refine rk_bind ih fun more hmore => ?_
                  cases more with
                  | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                  | some more =>
                    refine rk_pure (rk_raw_tail hmore fun G cov k n args' o e => ?_)
                    cases e
                    have hp : sc.p = p := (good_base G).2.2
                    have c := cov q items List.mem_cons_self
                    rw [hp] at c
                    exact fn_ref P G c ht k n rfl
            | prelude nm =>
              simp only [FnArgTarget.ordinaryRef]
              refine rk_bind (ea sc hb pt site items) fun out _ => ?_
              obtain ⟨o, rs⟩ := out
              cases o with
              | none => exact rk_pure fun _ _ _ ys hy => by cases hy
              | some xs =>
                refine rk_bind (ihf xs) fun res _ => ?_
                cases res with
                | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                | some args =>
                  refine rk_bind (rk_pure (R := fun a => a = some (XArg.entry (.prel nm) args none)) rfl)
                    fun arg harg => ?_
                  subst harg
                  refine rk_bind ih fun more hmore => ?_
                  cases more with
                  | none => exact rk_pure fun _ _ _ ys hy => by cases hy
                  | some more => exact rk_pure (rk_raw_tail hmore fun _ _ _ _ _ _ e => by cases e)
        · exact rk_pure fun _ _ _ ys hy => by cases hy
      | _ =>
        simp only [resolveFnsAt]
        exact rk_keep ih

/-- An entry's item gives its function parameter or its raw function. -/
theorem entry_shape {n : Nat} {sc : NameScope} {pt : Point} {site : Site} {b : DeclView}
    {e : Modules.BindEntry} (he : e ∈ b.entries) :
    RKeeps pr l3 p m (expandItemAt n sc pt site (entryItem e))
      (fun res => ∀ xs, res = .ok xs → EntryShape b xs) := by
  unfold entryItem
  split
  case isFalse =>
    unfold expandItemAt
    refine rk_pure fun xs hx => ?_
    first
      | (simp [elab_nil, Except.map] at hx; done)
      | (rw [elab_nil] at hx; cases hx)
  simp only [entryStream, expandItemAt]
  split
  · split
    · split
      · exact rk_pure fun xs hx => by cases hx
      · refine rk_pure fun xs hx => ?_
        cases hx
        intro x hx'
        rcases List.mem_singleton.mp hx' with rfl
        exact .inl ⟨_, rfl⟩
    · split
      · refine rk_pure fun xs hx => ?_
        cases hx
        intro x hx'
        rcases List.mem_singleton.mp hx' with rfl
        exact .inr ⟨e, he, _, rfl⟩
      · exact rk_pure fun xs hx => by cases hx
  · exact rk_pure fun xs hx => by cases hx

theorem entries_shape {n : Nat} {sc : NameScope} {pt : Point} {site : Site} {b : DeclView}
    (items : List TyW) (hitems : ∀ t ∈ items, ∃ e ∈ b.entries, t = entryItem e) :
    RKeeps pr l3 p m (expandArgsAt n sc pt site items)
      (fun out => ∀ xs, out.1 = some xs → EntryShape b xs) := by
  unfold expandArgsAt
  refine rk_bind (rk_mapM (R := fun _ res => ∀ xs, res = .ok xs → EntryShape b xs) items
    fun t ht => ?_) fun rs hrs => ?_
  · obtain ⟨e, he, rfl⟩ := hitems t ht
    exact entry_shape he
  · refine rk_pure fun xs hx => ?_
    obtain ⟨gs, hgs, rfl⟩ := option_map_some hx
    intro x hx'
    obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx'
    obtain ⟨_, _, ok⟩ := hrs _ (mapM_toOption hgs g hg)
    exact ok g rfl x hxg

theorem shape_fns {b : DeclView} {xs : List XArg} (h : EntryShape b xs) : Fns p m xs := by
  intro k n args o mem
  rcases h _ mem with ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> cases e

theorem bind_fns_zero : RBA pr l3 p m 0 := by
  intro sc hb r b
  simp only [bindingArgsAt]
  exact rk_pure fun _ xs hx => by cases hx

theorem bind_fns (P : Prem pr l3 p m u0) {d : Nat} (rf : RRF pr l3 p m d) : RBA pr l3 p m (d + 1) := by
  intro sc hb r b
  rw [bindingArgsAt]
  refine rk_read ?_
  dsimp only
  split
  · exact rk_pure fun _ xs hx => by cases hx
  · rename_i bsc hs
    have bb : Base pr l3 p bsc := scope_base hb hs
    split
    · rename_i app tail happ
      refine rk_bind (entries_shape (b := b) _ (fun t ht => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
        exact ⟨e, he, rfl⟩)) fun out hout => ?_
      split
      · rename_i xs _
        refine rk_bind (rf bsc bb none b.site _ _) fun res hres => ?_
        split
        · refine rk_pure fun good ys hy => ?_
          cases hy
          have G : Good pr l3 p m bsc := good bsc ((scope_eq hb r b).symm.trans hs)
          have shape : EntryShape bsc.d xs := by
            rw [scope_decl hs]
            exact hout xs (by first | rfl | assumption)
          exact fns_append (fns_app app)
            (fns_mark r (hres G (entries_cov P.C G shape).1 (shape_fns shape) _ (by first | rfl | assumption)))
        · exact rk_pure fun _ ys hy => by cases hy
      · exact rk_pure fun _ ys hy => by cases hy
    · exact rk_pure fun _ ys hy => by cases hy

theorem expand_fns (P : Prem pr l3 p m u0) :
    ∀ n, RBA pr l3 p m n ∧ REA pr l3 p m n ∧ RRF pr l3 p m n
  | 0 =>
    have ba := bind_fns_zero
    have ea := list_fns (item_fns P ba)
    ⟨ba, ea, resolve_fns P ba ea⟩
  | n + 1 =>
    have ba := bind_fns P (expand_fns P n).2.2
    have ea := list_fns (item_fns P ba)
    ⟨ba, ea, resolve_fns P ba ea⟩

/-! ## A call's callee -/

theorem roleCovered_function {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {use : NameUse}
    (path : use.path = q) (dom : use.domain = .lexical) (admits : use.admits = [.function])
    (h : SourceRecord.roleCovered f r (fnArgUse q none default) = true) :
    SourceRecord.roleCovered f r use = true := by
  unfold SourceRecord.roleCovered at h ⊢
  apply List.all_eq_true.mpr
  intro dm hd
  rw [path]
  refine List.all_eq_true.mp h dm ?_
  unfold NameDomain.qualifiedDomains at hd ⊢
  rw [dom, admits] at hd
  obtain ⟨hm, ha⟩ := List.mem_filter.mp hd
  refine List.mem_filter.mpr ⟨hm, ?_⟩
  cases dm <;> simp_all [fnArgUse, DeclClass.useClass]

/-- The use `rawArgRefinement` looks a call's callee up by. -/
abbrev rawCalleeUse (i : Nat) (c : Modules.CallW) : NameUse :=
  { path := c.callee, domain := .lexical, admits := [.function], role := "callee name",
    point := some i, site := c.site }

theorem callee_lookup (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {i : Nat}
    {c : Modules.CallW} (hc : (i, c) ∈ sc.d.writtenCalls) :
    lookup (onto (read p m).program sc) (rawCalleeUse i c) = lookup sc (rawCalleeUse i c) := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have hd : sc.d ∈ (p.view sc.f).decls := (mem_moduleDecls (retained_decl h.ret)).2
  have cc := call_cov fmt hd hc
  cases ht : InputTyping.typeNamed c with
  | false =>
    have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (rawCalleeUse i c) = true :=
      roleCovered_function (q := c.callee) rfl rfl rfl (cc.2 ht)
    exact lookup_onto P.L h cov
  | true =>
    have cg := cc.1 ht
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact EntryChange.RecordReads.lookupEq (NameScope.of pr l3 p n f d) (retained_path_reads fmt sp ret)
      (u := rawCalleeUse i c) (group_reads fmt sp ret cg)

theorem callee_reached (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {i : Nat}
    {c : Modules.CallW} (hc : (i, c) ∈ sc.d.writtenCalls) {r : DeclRef} {d : DeclView}
    {cls : DeclClass} (hl : lookup sc (rawCalleeUse i c) = .ok (.target (.decl r d) cls)) :
    Reached p m r d := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have hd : sc.d ∈ (p.view sc.f).decls := (mem_moduleDecls (retained_decl h.ret)).2
  have cc := call_cov fmt hd hc
  cases ht : InputTyping.typeNamed c with
  | false =>
    have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (rawCalleeUse i c) = true :=
      roleCovered_function (q := c.callee) rfl rfl rfl (cc.2 ht)
    exact target_reached P.L h cov hl
  | true =>
    have cg := cc.1 ht
    have hq : c.callee.root = .here ∨ c.callee ∈ (p.view sc.f).references := by
      by_cases hr : c.callee.root = .here
      · exact .inl hr
      · exact .inr (covered_ref cg hr (group_qualified c.callee none default))
    obtain ⟨n, f, d0, ret, rfl⟩ := h
    exact lookup_reached_ref fmt P.hm sp ret (u := rawCalleeUse i c) hq hl

/-! ## A written list's function arguments -/

/-- One written item of an application, expanded, with its site. -/
def expandOne (depth : Nat) (sc : NameScope) (pt : Point) :
    Modules.TyW × Site → StateM BindingMemo (Option (List (XArg × Site × Modules.TyW)))
  | (w, site) => do
    let expanded ← expandItemAt depth sc pt site w
    return expanded.toOption.map fun args => args.map fun x => (x, site, w)

def expandWritten (depth : Nat) (sc : NameScope) (pt : Point) (written : List (Modules.TyW × Site)) :
    StateM BindingMemo (Option (List (XArg × Site × Modules.TyW) × BindingMemo)) := do
  let items ← written.mapM (expandOne depth sc pt)
  let memo ← get
  return (items.mapM id).map fun xs => (xs.flatten, memo)

/-- The refinement of one function argument of an application. -/
def refineOne (depth : Nat) (sc csc : NameScope) (pt : Point) (xs : List XArg) (memo : BindingMemo) :
    Nat × XArg × Site × Modules.TyW → Option Staged
  | (k, t, site, w) => do
    let .fnArg q n a :: rest := w | none
    let (qualifier, _, _) ← fnArgumentItems n a rest
    let formal ← fnFormalSignature csc k xs
    let read := resolveFnsAt depth sc pt site (w.length + 1) [t]
    let some [actual] := read.run' memo | none
    let spelling := qualifiedCalleeSpelling q (qualifier.map argumentSpelling)
    (refineActual sc site spelling formal actual).map fun r => (Modules.Stage.semantic, r)

theorem refineArguments_shape (sc csc : NameScope) (pt : Point) (written : List (Modules.TyW × Site)) :
    refineArguments sc csc pt written =
      if !written.any (fun (w, _) => match w with | .fnArg .. :: _ => true | _ => false) then [] else
      match (expandWritten (L3.FullArguments.bound sc.p + 1) sc pt written).run' [] with
      | some (expanded, memo) =>
        let ps := expandParams csc csc.d.header.generics
        let xs := expanded.map Prod.fst
        if !kindsAgree ps xs then []
        else (Modules.indexed ((ps.zip expanded).filterMap fun
            | (.fn .., actual) => some actual
            | _ => none)).filterMap
          (refineOne (L3.FullArguments.bound sc.p + 1) sc csc pt xs memo)
      | none => [] := by
  rfl

/-- Two computations that run alike from a state give the same value from it. -/
theorem run'_congr {σ α : Type} {a b : StateM σ α} {s : σ} (h : a.run s = b.run s) :
    a.run' s = b.run' s :=
  congrArg Prod.fst h

theorem mem_mapM_id {α : Type} : ∀ {rs : List (Option α)} {xs : List α}, rs.mapM id = some xs →
    ∀ x ∈ xs, some x ∈ rs
  | [], xs, h, x, hx => by
    rw [List.mapM_nil] at h
    cases h
    cases hx
  | r :: rs, xs, h, x, hx => by
    rw [List.mapM_cons] at h
    cases r with
    | none => cases h
    | some a =>
      cases h' : rs.mapM id with
      | none =>
        rw [h'] at h
        cases h
      | some ys =>
        rw [h'] at h
        cases h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mapM_id h' x hx)

theorem expandWritten_twin (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {dQ d : Nat} (hQ : ExpansionMemo.Path (onto (read p m).program sc) [] dQ)
    (hP : ExpansionMemo.Path sc [] d) (A : BindRuns pr l3 p m dQ d) (pt : Point)
    (written : List (Modules.TyW × Site))
    (cov : ∀ x ∈ written, ∀ t ∈ x.1, TokCov sc.f (p.view sc.f) t) :
    Twin [] (fun o => ∀ expanded memo, o = some (expanded, memo) →
        Holds [] memo ∧ ∀ y ∈ expanded, RawsCovered p sc [y.1])
      (expandWritten dQ (onto (read p m).program sc) pt written) (expandWritten d sc pt written) := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  unfold expandWritten
  refine Twin.next (Twin.each (P := fun o => ∀ l, o = some l → ∀ y ∈ l, RawsCovered p sc [y.1])
    written fun x hx => ?_) fun items hitems => ?_
  · obtain ⟨w, site⟩ := x
    unfold expandOne
    refine Twin.next (item_twin P.L fmt sp A h hQ hP pt site w (cov _ hx)) fun e he => ?_
    refine Twin.ret _ fun l hl y hy => ?_
    obtain ⟨args, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hy
    have ok : e = .ok args := ok_of_toOption ha
    intro q items mem
    have same : XArg.raw q items = a := List.mem_singleton.mp mem
    rw [← same] at ha'
    exact he args ok q items ha'
  · refine Twin.next (Q := fun memo => Holds [] memo) (fun s hs => ⟨rfl, hs, hs⟩) fun memo hm => ?_
    refine Twin.ret _ fun expanded memo' eq => ?_
    obtain ⟨xs, hxs, e⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    subst e1
    subst e2
    refine ⟨hm, fun y hy => ?_⟩
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    exact hitems _ (mem_mapM_id hxs l hl) l rfl y hyl

theorem expandWritten_fns (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (d : Nat)
    (pt : Point) (written : List (Modules.TyW × Site))
    (cov : ∀ x ∈ written, ∀ t ∈ x.1, TokCov sc.f (p.view sc.f) t) :
    RKeeps pr l3 p m (expandWritten d sc pt written) (fun o => ∀ expanded memo, o = some (expanded, memo) →
      MemoFns pr l3 p m memo ∧ ∀ y ∈ expanded, Fns p m [y.1]) := by
  have hb : Base pr l3 p sc := good_base h
  have cv : ∀ x ∈ written, ∀ t ∈ x.1, Covered sc t := fun x hx t ht =>
    tokCov_covered h.p_eq (cov x hx t ht)
  unfold expandWritten
  refine rk_bind (rk_mapM (R := fun _ o => ∀ l, o = some l → ∀ y ∈ l, Fns p m [y.1]) written
    fun x hx => ?_) fun items hitems => ?_
  · obtain ⟨w, site⟩ := x
    unfold expandOne
    refine rk_bind (item_fns P (expand_fns P d).1 sc hb pt site w) fun e he => ?_
    refine rk_pure fun l hl y hy => ?_
    obtain ⟨args, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hy
    have fa := he h (cv _ hx) args (ok_of_toOption ha)
    intro k n args' o mem
    have same : XArg.entry (.decl k n) args' o = a := List.mem_singleton.mp mem
    rw [← same] at ha'
    exact fa k n args' o ha'
  · refine rk_bind rk_get fun memo hm => rk_pure fun expanded memo' eq => ?_
    obtain ⟨xs, hxs, e⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    subst e1
    subst e2
    refine ⟨hm, fun y hy => ?_⟩
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    obtain ⟨_, _, ok⟩ := hitems _ (mem_mapM_id hxs l hl)
    exact ok l rfl y hyl

theorem refineOne_onto (P : Prem pr l3 p m u0) {sc csc : NameScope} (h : Kept pr l3 p m sc)
    (hc : Kept pr l3 p m csc) (pt : Point) {dQ d : Nat}
    (hQ : ExpansionMemo.Path (onto (read p m).program sc) [] dQ) (hP : ExpansionMemo.Path sc [] d)
    (F : FnRuns pr l3 p m dQ d) (xs : List XArg) {memo : BindingMemo} (holds : Holds [] memo)
    (fns : MemoFns pr l3 p m memo) (x : Nat × XArg × Site × Modules.TyW)
    (raws : RawsCovered p sc [x.2.1]) (refs : Fns p m [x.2.1]) :
    refineOne dQ (onto (read p m).program sc) (onto (read p m).program csc) pt xs memo x =
      refineOne d sc csc pt xs memo x := by
  obtain ⟨k, t, site, w⟩ := x
  unfold refineOne
  dsimp only
  cases w with
  | nil => rfl
  | cons head rest =>
    cases head with
    | fnArg q n a =>
      dsimp only
      cases hf : fnArgumentItems n a rest with
      | none => rfl
      | some y =>
        obtain ⟨qualifier, items, tail⟩ := y
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [fnFormalSignature_onto P hc]
        cases hfs : fnFormalSignature csc k xs with
        | none => rfl
        | some formal =>
          simp only [Option.bind_some]
          generalize (Modules.WTok.fnArg q n a :: rest).length + 1 = fuel
          have twin := F [] sc h hQ hP pt site fuel [t] raws memo holds
          have e : (resolveFnsAt dQ (onto (read p m).program sc) pt site fuel [t]).run' memo =
              (resolveFnsAt d sc pt site fuel [t]).run' memo := run'_congr twin.1
          rw [e]
          have safe := ((expand_fns P d).2.2 sc (good_base h) pt site fuel [t] memo fns).2
          have rawcov : RawCov sc [t] := fun q' items' mem => by
            rw [h.p_eq]
            exact (raws q' items' mem).1
          cases hr : (resolveFnsAt d sc pt site fuel [t]).run' memo with
          | none => rfl
          | some l =>
            cases l with
            | nil => rfl
            | cons actual more =>
              cases more with
              | cons => rfl
              | nil =>
                have fa : Fns p m [actual] := safe h rawcov refs [actual] hr
                dsimp only
                rw [refineActual_onto P h site _ formal actual
                  (fun k' n' args o e' => fa k' n' args o (e' ▸ List.mem_cons_self))]
    | _ => rfl

theorem refineArguments_onto (P : Prem pr l3 p m u0) {sc csc : NameScope} (h : Kept pr l3 p m sc)
    (hc : Kept pr l3 p m csc) (pt : Point) (written : List (Modules.TyW × Site))
    (cov : ∀ x ∈ written, ∀ t ∈ x.1, TokCov sc.f (p.view sc.f) t) :
    refineArguments (onto (read p m).program sc) (onto (read p m).program csc) pt written =
      refineArguments sc csc pt written := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have hQ : ExpansionMemo.Path (onto (read p m).program sc) []
      (L3.FullArguments.bound (onto (read p m).program sc).p + 1) := ExpansionMemo.Path.start _
  have hP : ExpansionMemo.Path sc [] (L3.FullArguments.bound sc.p + 1) := ExpansionMemo.Path.start _
  obtain ⟨A, _, F⟩ := runs P.L fmt sp (L3.FullArguments.bound sc.p + 1)
    (L3.FullArguments.bound (onto (read p m).program sc).p + 1)
  rw [refineArguments_shape, refineArguments_shape]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  have twin := expandWritten_twin P h hQ hP A pt written cov
  have safe := expandWritten_fns P h (L3.FullArguments.bound sc.p + 1) pt written cov
  have e : (expandWritten (L3.FullArguments.bound (onto (read p m).program sc).p + 1)
        (onto (read p m).program sc) pt written).run' [] =
      (expandWritten (L3.FullArguments.bound sc.p + 1) sc pt written).run' [] :=
    run'_congr (twin [] Holds.empty).1
  have params : expandParams (onto (read p m).program csc) (onto (read p m).program csc).d.header.generics =
      expandParams csc csc.d.header.generics := expandParams_onto P hc
  rw [e, params]
  cases hr : (expandWritten (L3.FullArguments.bound sc.p + 1) sc pt written).run' [] with
  | none => simp only
  | some r =>
    obtain ⟨expanded, memo⟩ := r
    have facts := (twin [] Holds.empty).2.2 expanded memo hr
    have fns := (safe [] (fun _ _ _ h => nomatch h)).2 expanded memo hr
    dsimp only
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    refine InputTyping.filterMap_congr_mem fun x hx => ?_
    obtain ⟨⟨ps1, actual⟩, hz, hf⟩ := List.mem_filterMap.mp (List.of_mem_zip hx).2
    have hm : actual ∈ expanded := (List.of_mem_zip hz).2
    have ey : actual = x.2 := by cases ps1 <;> simp at hf <;> exact hf
    exact refineOne_onto P h hc pt hQ hP F _ facts.1 fns.1 x (ey ▸ facts.2 actual hm)
      (ey ▸ fns.2 actual hm)

/-! ## The sites of a call's arguments -/

/-- One step of `locatedArguments`. -/
def locStep (d : DeclView) (parent : Site) (root : Option Nat) :
    Nat × Nat × List (Modules.TyW × Site) → Modules.TyW → Nat × Nat × List (Modules.TyW × Site)
  | (token, ordinal, sites), w =>
    let raw := (d.rawArgSites.lookup ordinal).getD parent
    let site := match root with
      | some r => (d.sitesAt r token raw).argument
      | none => raw
    (token + w.length, ordinal + rawCount w, (w, site) :: sites)

theorem loc_fold (d : DeclView) (parent : Site) (root : Option Nat) :
    ∀ (items : List Modules.TyW) (s : Nat × Nat × List (Modules.TyW × Site)),
      ∀ x ∈ (items.foldl (locStep d parent root) s).2.2, x ∈ s.2.2 ∨ x.1 ∈ items
  | [], s, x, h => .inl h
  | w :: ws, s, x, h => by
    rw [List.foldl_cons] at h
    rcases loc_fold d parent root ws _ x h with h | h
    · obtain ⟨token, ordinal, sites⟩ := s
      simp only [locStep] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr List.mem_cons_self
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem located_mem (d : DeclView) (parent : Site) (root : Option Nat) (token ordinal : Nat)
    (items : List Modules.TyW) : ∀ x ∈ locatedArguments d parent root token ordinal items, x.1 ∈ items := by
  intro x hx
  have e : locatedArguments d parent root token ordinal items =
      (items.foldl (locStep d parent root) (token, ordinal, [])).2.2.reverse := by
    rfl
  rw [e, List.mem_reverse] at hx
  rcases loc_fold d parent root items (token, ordinal, []) x hx with h | h
  · cases h
  · exact h

theorem callArguments_mem {d : DeclView} {i : Nat} {c : Modules.CallW} {x : Modules.TyW × Site}
    (h : x ∈ callArgumentSites d i c) : x.1 ∈ c.targs := by
  unfold callArgumentSites at h
  exact located_mem _ _ _ _ _ _ x h

/-! ## The raw function readers -/

theorem rawArgRefinement_shape (sc : NameScope) (i : Nat) (c : Modules.CallW) :
    rawArgRefinement sc i c =
      match lookup sc (rawCalleeUse i c) with
      | .ok (.target (.decl r cd) _) =>
        match scopeOf sc r cd with
        | some csc => refineArguments sc csc (some i) (callArgumentSites sc.d i c)
        | none => []
      | _ => [] := by
  rfl

theorem rawArgRefinement_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {i : Nat} {c : Modules.CallW} (hc : (i, c) ∈ sc.d.writtenCalls) :
    rawArgRefinement (onto (read p m).program sc) i c = rawArgRefinement sc i c := by
  have fmt := P.C.source
  rw [rawArgRefinement_shape, rawArgRefinement_shape, callee_lookup P h hc]
  cases hl : lookup sc (rawCalleeUse i c) with
  | error _ => simp only
  | ok found =>
    cases found with
    | «local» _ => simp only
    | target t cls =>
      cases t with
      | decl r cd =>
        have reach := callee_reached P h hc hl
        dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : scopeOf sc r cd with
        | none => simp only [Option.map_none]
        | some csc =>
          have kc := Reached.kept h.prog reach hs
          simp only [Option.map_some, onto_d]
          exact refineArguments_onto P h kc (some i) _ (fun y hy t ht =>
            written_call_cov fmt h hc y.1 (List.mem_append_right _ (callArguments_mem hy)) t ht)
      | _ => simp only

theorem nestedArgRefinement_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} (ordinal : Nat) {site : Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, site, q, k, a, rest) ∈ rawTokens sc.d) :
    nestedArgRefinement (onto (read p m).program sc) pt ordinal site q k a rest =
      nestedArgRefinement sc pt ordinal site q k a rest := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have cov := raw_token_covered fmt h hx
  have restcov := raw_rest_cov fmt h hx
  unfold nestedArgRefinement
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  cases hf : fnArgumentItems k a rest with
  | none => rfl
  | some trip =>
    obtain ⟨qualifier, items, tail⟩ := trip
    dsimp only
    rw [fnArgTarget_onto P.L fmt sp h cov pt site qualifier]
    cases ht : fnArgTarget sc q pt site qualifier with
    | error _ => rfl
    | ok target =>
      cases target with
      | source r d =>
        have reach : Reached p m r d := by
          obtain ⟨cls, hl⟩ := source_lookup ht
          exact (fnHead_name P.C P.L P.hm h cov pt site).2 r d cls hl
        dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : scopeOf sc r d with
        | none => rfl
        | some csc =>
          have kc := Reached.kept h.prog reach hs
          simp only [Option.map_some, onto_d]
          exact refineArguments_onto P h kc pt _ (fun y hy t ht =>
            restcov t (fnArgument_sub hf y.1 (located_mem _ _ _ _ _ _ y hy) t ht))
      | _ => rfl

theorem rawArgsOf_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    rawArgsOf (onto (read p m).program sc) sc.d = rawArgsOf sc sc.d := by
  unfold rawArgsOf
  refine app_eq (flatMap_congr' fun x hx => ?_) (flatMap_congr' fun y hy => ?_)
  · obtain ⟨ordinal, pt, site, q, k, a, rest⟩ := x
    have hx' := (List.of_mem_zip hx).2
    dsimp only
    exact app_eq (rawArgFaults_onto P h hx' _) (nestedArgRefinement_onto P h ordinal hx')
  · obtain ⟨i, c⟩ := y
    exact rawArgRefinement_onto P h hy

/-! ## A binding's entries -/

/-- The refinement of one entry against its member's formal. -/
def entryOne (sc isc : NameScope) (i : DeclView) (app : List XArg) (e : Modules.BindEntry) :
    Option Staged := do
  let mem ← i.members.find? (·.name == e.member)
  let [actual] ← (resolveFns sc none e.site [entryItem e]).run' [] | none
  let sig := mem.sig
  let formal := instantiateSignature isc sig.params sig.results sig.row sig.waits (XArg.types app)
    (XArg.consts app)
  (refineActual sc e.site e.member formal actual).map fun r => (Modules.Stage.semantic, r)

theorem resolved_fns (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {e : Modules.BindEntry} (he : e ∈ sc.d.entries) :
    ∀ ys, (resolveFns sc none e.site [entryItem e]).run' [] = some ys → Fns p m ys := by
  have safe : RKeeps pr l3 p m (resolveFns sc none e.site [entryItem e])
      (fun o => ∀ ys, o = some ys → Fns p m ys) := by
    unfold resolveFns
    dsimp only
    refine rk_bind (entries_shape (b := sc.d) [entryItem e]
      (fun t ht => ⟨e, he, List.mem_singleton.mp ht⟩)) fun out hout => ?_
    obtain ⟨o, rs⟩ := out
    cases o with
    | none =>
      dsimp only
      exact rk_pure fun ys hy => by cases hy
    | some xs =>
      have shape : EntryShape sc.d xs := hout xs rfl
      have raw : RawCov sc xs := (entries_cov P.C h shape).1
      dsimp only
      refine rk_weaken ((expand_fns P _).2.2 sc (good_base h) none e.site _ xs) fun res hres ys hy => ?_
      exact hres h raw (shape_fns shape) ys hy
  exact (safe [] (fun _ _ _ h => nomatch h)).2

theorem entryOne_onto (P : Prem pr l3 p m u0) {sc isc : NameScope} (h : Kept pr l3 p m sc)
    (kb : Kept pr l3 p m isc) {i : DeclView} (bsd : isc.d = i) (app : List XArg)
    {e : Modules.BindEntry} (he : e ∈ sc.d.entries) :
    entryOne (onto (read p m).program sc) (onto (read p m).program isc) i app e =
      entryOne sc isc i app e := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have ecov : ∀ w ∈ [entryItem e], ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    exact entry_cov fmt h _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  have res : (resolveFns (onto (read p m).program sc) none e.site [entryItem e]).run' [] =
      (resolveFns sc none e.site [entryItem e]).run' [] :=
    run'_congr (args_agree P.L fmt sp h none e.site ecov).2
  unfold entryOne
  cases hfind : i.members.find? (·.name == e.member) with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some mm =>
    have hmm : mm ∈ isc.d.members := bsd ▸ List.mem_of_find?_eq_some hfind
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [res]
    cases hr : (resolveFns sc none e.site [entryItem e]).run' [] with
    | none => simp only [Option.bind_none]
    | some l =>
      cases l with
      | nil => simp only [Option.bind_some]
      | cons actual more =>
        cases more with
        | cons => simp only [Option.bind_some]
        | nil =>
          have fa := resolved_fns P h he [actual] hr
          simp only [Option.bind_some]
          rw [instantiate_onto P kb mm.sig.params mm.sig.results mm.sig.row mm.sig.waits
              (XArg.types app) (XArg.consts app) (fun x hx => ⟨_, InputTyping.memberMem hmm hx⟩),
            refineActual_onto P h e.site e.member _ actual
              (fun k n args o e' => fa k n args o (e' ▸ List.mem_cons_self))]

theorem entryFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    entryFaults (onto (read p m).program sc) sc.d = entryFaults sc sc.d := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  unfold entryFaults
  cases hb : sc.d.bindsTo with
  | none => simp only
  | some x =>
    obtain ⟨q, args⟩ := x
    dsimp only
    obtain ⟨tcov, gcov⟩ := kept_args fmt h hb
    have bcov : SourceRecord.roleCovered sc.f (p.view sc.f) (bindUse q sc.d.site) = true :=
      nominal_covered rfl rfl rfl gcov
    have flat : ∀ w ∈ args, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := fun w hw => tokCov_of (tcov w hw)
    have hx : (expandArgs (onto (read p m).program sc) none sc.d.site args).1 =
        (expandArgs sc none sc.d.site args).1 :=
      congrArg Prod.fst (args_agree P.L fmt sp h none _ flat).1
    rw [lookup_onto P.L h bcov]
    cases hl : lookup sc (bindUse q sc.d.site) with
    | error _ => simp only
    | ok found =>
      cases found with
      | «local» _ => simp only
      | target t cls =>
        cases t with
        | decl ir i =>
          have reach := target_reached P.L h bcov hl
          dsimp only
          rw [scopeOf_onto h.p_eq reach, hx]
          cases hs : scopeOf sc ir i with
          | none => simp only [Option.map_none]
          | some isc =>
            have kb := Reached.kept h.prog reach hs
            have bsd : isc.d = i := scope_binding hs
            simp only [Option.map_some]
            cases happ : (expandArgs sc none sc.d.site args).1 with
            | none => simp only
            | some app =>
              dsimp only
              refine InputTyping.filterMap_congr_mem fun e he => ?_
              exact entryOne_onto P h kb bsd app he
        | _ => simp only

end Kernel.L3.ModuleInput
