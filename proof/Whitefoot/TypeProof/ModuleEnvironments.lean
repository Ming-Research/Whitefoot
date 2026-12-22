import Whitefoot.TypeProof.ExpansionRuns

/-! # CONST-2's interface environments on a module's restricted input

`interfaceConstEnv` evaluates the consts an interface record declares and
takes the consts of the modules they name from those modules' interfaces in
turn. The restricted program and the original read the same interface
declarations (`Lookups.foreign`, `Lookups.own`), read each const's value,
type and IDENTs alike in its kept scope (`ExpansionReads`,
`ExpansionRuns`), and evaluate at types on which the two inventories agree
(`InventoryAgreement`). An IDENT's lookup finds a const of the checked
module or of one of its requested interfaces (`Lookups.reached`), so an
induction on the depth over those modules gives `Environments`, both
programs taking the same depth (`depthEq`). -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView CVTok)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Lists -/

private theorem filterMap_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem flatMap_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem all_mem {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      all_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem foldl_mem {γ β : Type} {f g : γ → β → γ} :
    ∀ (l : List β) (a : γ), (∀ a b, b ∈ l → f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h a b List.mem_cons_self]
    exact foldl_mem l _ fun a' b' hb => h a' b' (List.mem_cons_of_mem _ hb)

/-- Two folds agree while an invariant of the second one's accumulator
holds at every step. -/
private theorem foldl_inv {γ β : Type} {f g : γ → β → γ} (I : γ → Prop)
    (eq : ∀ a b, I a → f a b = g a b) (keep : ∀ a b, I a → I (g a b)) :
    ∀ (l : List β) (a : γ), I a → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, ha => by
    rw [List.foldl_cons, List.foldl_cons, eq a b ha]
    exact foldl_inv I eq keep l (g a b) (keep a b ha)

private theorem foldl_keep {γ β : Type} {g : γ → β → γ} (I : γ → Prop) (keep : ∀ a b, I a → I (g a b)) :
    ∀ (l : List β) (a : γ), I a → I (l.foldl g a)
  | [], _, ha => ha
  | b :: l, a, ha => foldl_keep I keep l (g a b) (keep a b ha)

/-! ## Evaluation at types both inventories read alike -/

section Evaluation

mutual
/-- `evalCV` reads the inventory only at a `Known` type and at the types it
descends to, where the two inventories agree. -/
theorem evalCV_agree (h : InventoryAgreement pr l3 p m) (env : ConstEnv) :
    ∀ (cv : CValue) (t : Ty), ModuleTables.Known (key p m) t →
    evalCV ((read p m).inventory pr l3) env cv t = evalCV (Inventory.ofProgram pr l3 p) env cv t
  | .ident x, t, kt => by
    simp only [evalCV, (h.rows t kt).1]
  | .list items, t, kt => by
    obtain ⟨r1, -, r3⟩ := h.rows t kt
    simp only [evalCV, r1, r3]
    split
    · rw [evalList_agree h env items _ (h.elements t kt _ (by assumption))]
    · rfl
  | .str text, t, kt => by
    obtain ⟨r1, -, r3⟩ := h.rows t kt
    simp only [evalCV, r1, r3]
  | .construct ty variant names values, t, kt => by
    obtain ⟨r1, r2, -⟩ := h.rows t kt
    simp only [evalCV, r1, r2]
    clear r1 r2
    revert kt
    split
    · intro _
      rfl
    · split
      · intro kt
        rw [evalFields_agree h env values _ _ fun x hx => ?_]
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact h.fields _ _ _ _ kt _ (by assumption) f (List.mem_append_left _ hf)
      · intro kt
        split
        · rw [evalFields_agree h env values _ _ fun x hx => ?_]
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
          exact h.fields _ _ _ _ kt _ (by assumption) f
            (List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨_, List.mem_of_find?_eq_some (by assumption), hf⟩))
        · rfl
      · intro _
        rfl
  | .num _ _, t, _ => by cases t <;> simp [evalCV]
  | .floatLit _ _, t, _ => by cases t <;> simp [evalCV]
  | .unitLit, t, _ => by cases t <;> simp [evalCV]
  | .unresolved _ _, t, _ => by cases t <;> simp [evalCV]

theorem evalList_agree (h : InventoryAgreement pr l3 p m) (env : ConstEnv) :
    ∀ (vs : List CValue) (e : Ty), ModuleTables.Known (key p m) e →
    evalList ((read p m).inventory pr l3) env vs e = evalList (Inventory.ofProgram pr l3 p) env vs e
  | [], _, _ => by simp only [evalList]
  | c :: cs, e, ke => by
    simp only [evalList, evalCV_agree h env c e ke, evalList_agree h env cs e ke]

theorem evalFields_agree (h : InventoryAgreement pr l3 p m) (env : ConstEnv) :
    ∀ (vs : List CValue) (ts : List Ty) (fault : CFault),
    (∀ t ∈ ts, ModuleTables.Known (key p m) t) →
    evalFields ((read p m).inventory pr l3) env vs ts fault =
      evalFields (Inventory.ofProgram pr l3 p) env vs ts fault
  | [], [], _, _ => by simp only [evalFields]
  | c :: cs, t :: ts, fault, k => by
    simp only [evalFields, evalCV_agree h env c t (k t List.mem_cons_self),
      evalFields_agree h env cs ts fault fun x hx => k x (List.mem_cons_of_mem _ hx)]
  | [], _ :: _, _, _ => by simp [evalFields]
  | _ :: _, [], _, _ => by simp [evalFields]
end

end Evaluation

/-- One pass of `evalConsts` over one const. -/
private def passStep (inv : Inventory) (env : ConstEnv) (c : ConstItem) : ConstEnv :=
  if env.any (·.1 == c.name) then env
  else if c.value.idents.all (fun x => env.any (·.1 == x)) then
    (match evalCV inv env c.value c.ty with
      | .ok v => env ++ [(c.name, c.ty, v)]
      | .error _ => env)
  else env

private theorem consts_def (inv : Inventory) (seed : ConstEnv) (items : List ConstItem) :
    evalConsts inv seed items =
      (List.range items.length).foldl (fun env _ => items.foldl (passStep inv) env) seed := rfl

/-- CONST-2's evaluation of consts whose types are `Known`. -/
theorem consts_eq (h : InventoryAgreement pr l3 p m) {seed : ConstEnv} {items : List ConstItem}
    (k : ∀ c ∈ items, ModuleTables.Known (key p m) c.ty) :
    evalConsts ((read p m).inventory pr l3) seed items = evalConsts (Inventory.ofProgram pr l3 p) seed items := by
  rw [consts_def, consts_def]
  have inner : ∀ env : ConstEnv,
      items.foldl (passStep ((read p m).inventory pr l3)) env =
        items.foldl (passStep (Inventory.ofProgram pr l3 p)) env := fun env =>
    foldl_mem items env fun env c hc => by
      unfold passStep
      rw [evalCV_agree h env c.value c.ty (k c hc)]
  simp only [inner]

/-! ## The value a kept const writes -/

/-- A stream position whose remaining tokens are tokens of `ts`. -/
abbrev StreamWithin (ts : List CVTok) (a : Option (List CValue × List CVTok)) : Prop :=
  ∀ vs r, a = some (vs, r) → ∀ t ∈ r, t ∈ ts

/-- `cvalueOf` passes on only tokens of its input. -/
theorem cvalue_rest (sc : NameScope) : ∀ (fuel : Nat) (ts : List CVTok) (v : CValue) (r : List CVTok),
    cvalueOf sc ts fuel = some (v, r) → ∀ t ∈ r, t ∈ ts
  | 0, ts, _, _, e => by cases ts <;> simp [cvalueOf] at e
  | _ + 1, [], _, _, e => by simp [cvalueOf] at e
  | fuel + 1, tok :: rest, v, r, e => by
    have start : StreamWithin rest (some ([], rest)) := by
      intro vs r' e'
      cases e'
      exact fun t ht => ht
    cases tok with
    | list n =>
      simp only [cvalueOf] at e
      obtain ⟨⟨vs, r0⟩, hf, he⟩ := Option.map_eq_some_iff.mp e
      have k : StreamWithin rest (some (vs, r0)) := by
        rw [← hf]
        refine foldl_keep (StreamWithin rest) (fun a _ ha => ?_) _ _ start
        intro vs' r' e'
        cases a with
        | none => simp at e'
        | some x =>
          obtain ⟨vs0, r1⟩ := x
          simp only [Option.bind_some] at e'
          obtain ⟨⟨v1, r2⟩, h1, h2⟩ := Option.map_eq_some_iff.mp e'
          simp only [Prod.mk.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          exact fun t ht => ha vs0 r1 rfl t (cvalue_rest sc fuel r1 v1 _ h1 t ht)
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact fun t ht => List.mem_cons_of_mem _ (k vs _ rfl t ht)
    | construct q targs variant fields =>
      simp only [cvalueOf] at e
      obtain ⟨⟨vs, r0⟩, hf, he⟩ := Option.map_eq_some_iff.mp e
      have k : StreamWithin rest (some (vs, r0)) := by
        rw [← hf]
        refine foldl_keep (StreamWithin rest) (fun a _ ha => ?_) _ _ start
        intro vs' r' e'
        cases a with
        | none => simp at e'
        | some x =>
          obtain ⟨vs0, r1⟩ := x
          simp only [Option.bind_some] at e'
          obtain ⟨⟨v1, r2⟩, h1, h2⟩ := Option.map_eq_some_iff.mp e'
          simp only [Prod.mk.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          exact fun t ht => ha vs0 r1 rfl t (cvalue_rest sc fuel r1 v1 _ h1 t ht)
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact fun t ht => List.mem_cons_of_mem _ (k vs _ rfl t ht)
    | _ =>
      simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact fun t ht => List.mem_cons_of_mem _ ht

private theorem mem_indexed {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ i, (i, x) ∈ Modules.indexed xs := by
  have e : (Modules.indexed xs).map Prod.snd = xs := by
    apply List.ext_getElem
    · simp [Modules.indexed]
    · intro i _ _
      simp [Modules.indexed, List.getElem_zip]
  rw [← e] at hx
  obtain ⟨⟨i, y⟩, hm, rfl⟩ := List.mem_map.mp hx
  exact ⟨i, hm⟩

/-- A construction a `cvalue` writes is one of the declaration's
initializer calls. -/
theorem ctor_call {d : DeclView} {q : Modules.Path} {args : List Modules.TyW} {member : Option String}
    {fields : List String} (mem : CVTok.construct q args member fields ∈ d.cvalue) :
    ∃ c ∈ d.initializerCalls, c.callee = q ∧ c.bare = args ∧ c.member = member := by
  have hc : (q, args, member) ∈ d.cvalue.filterMap (fun t => match t with
      | .construct q args v _ => some (q, args, v)
      | _ => none) := List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨i, hi⟩ := mem_indexed hc
  let c : Modules.CallW :=
    { callee := q, bare := args, member := member,
      site := (d.sitesAt (d.constHeader.length + i) 0 d.site).argument }
  refine ⟨c, ?_, rfl, rfl, rfl⟩
  unfold Modules.DeclView.initializerCalls
  exact List.mem_map.mpr ⟨(i, q, args, member), hi, rfl⟩

private theorem raw_sub {pt0 : Point} {s0 : Modules.Site} {pt : Point} {s : Modules.Site}
    {q : Modules.Path} {k a : Nat} {rest : Modules.TyW} : ∀ {w : Modules.TyW},
    (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 w → Modules.WTok.fnArg q k a ∈ w ∧ ∀ t ∈ rest, t ∈ w
  | [], h => by simp [rawIn] at h
  | t :: ws, h => by
    cases t with
    | fnArg q' k' a' =>
      have h' : (pt, s, q, k, a, rest) ∈ (pt0, s0, q', k', a', ws) :: rawIn pt0 s0 ws := h
      rcases List.mem_cons.mp h' with e | h'
      · simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := e
        exact ⟨List.mem_cons_self, fun t ht => List.mem_cons_of_mem _ ht⟩
      · obtain ⟨a1, a2⟩ := raw_sub h'
        exact ⟨List.mem_cons_of_mem _ a1, fun t ht => List.mem_cons_of_mem _ (a2 t ht)⟩
    | _ =>
      have h' : (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 ws := h
      obtain ⟨a1, a2⟩ := raw_sub h'
      exact ⟨List.mem_cons_of_mem _ a1, fun t ht => List.mem_cons_of_mem _ (a2 t ht)⟩

section Reads
variable (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
include look fmt sp

/-- The ordinary function a covered function argument names in a kept scope. -/
theorem fnTarget_onto {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Modules.Site) :
    fnTarget (onto (read p m).program sc) q pt s = fnTarget sc q pt s := by
  unfold fnTarget
  cases hq : q.memberQualifier? with
  | none =>
    have c0 : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true := by
      simpa only [fnArgNameUse, hq] using cov
    have c : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q pt s) = true := c0
    rw [lookup_onto look h c]
  | some g => rw [member_onto fmt sp h (u := fnArgUse q pt s) hq]

/-- The head of a construction a kept const writes: its type callee, its
function arguments and its expansion. -/
theorem head_onto {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path} {args : List Modules.TyW}
    {member : Option String} {fields : List String} (mem : CVTok.construct q args member fields ∈ sc.d.cvalue) :
    initializerHead (onto (read p m).program sc) q args member = initializerHead sc q args member := by
  obtain ⟨c, hc, hq, ha, _⟩ := ctor_call mem
  have argCov : ∀ w ∈ args, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
    rw [← ha]
    exact init_cov fmt h hc
  have flatCov : ∀ t ∈ args.flatten, TokCov sc.f (p.view sc.f) t := fun t ht => by
    obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
    exact argCov w hw t htw
  have headCov : TokCov sc.f (p.view sc.f) (.name q c.bare.length) := by
    have mem' : ((none : Point), Modules.WTok.name c.callee c.bare.length :: c.bare.flatten, c.site) ∈
        rawItems sc.d :=
      List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have cov := kept_items fmt h _ _ _ mem' _ List.mem_cons_self
    rw [hq] at cov
    exact cov
  have useCov : SourceRecord.roleCovered sc.f (p.view sc.f) (typeCalleeUse q none member sc.d.site) = true := by
    have g := group_tok headCov none default
    cases member <;> exact g
  have tc : typeCallee (onto (read p m).program sc) none q member sc.d.site =
      typeCallee sc none q member sc.d.site := by
    have hs : (onto (read p m).program sc).p.stdRoot = sc.p.stdRoot := by
      rw [h.p_eq]
      exact readStd p m
    unfold typeCallee
    rw [lookup_onto look h useCov, hs]
  have ex : expandArgs (onto (read p m).program sc) none sc.d.site args = expandArgs sc none sc.d.site args :=
    (args_agree look fmt sp h none sc.d.site argCov).1
  have fr : initializerFunctionsResolved (onto (read p m).program sc) args =
      initializerFunctionsResolved sc args := by
    unfold initializerFunctionsResolved
    rw [onto_d]
    apply all_mem
    intro x hx
    obtain ⟨pt, s, q', k, a, rest⟩ := x
    obtain ⟨tok, sub⟩ := raw_sub hx
    dsimp only
    rw [fnTarget_onto look fmt sp h (fnArg_tok (flatCov _ tok)) pt s]
    cases hf : fnArgumentItems k a rest with
    | none => simp
    | some y =>
      obtain ⟨qual, items, tail⟩ := y
      have icov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t :=
        fun w hw t ht => flatCov t (sub t (fnArgument_sub hf w hw t ht))
      simp only [Option.bind_some]
      rw [(args_agree look fmt sp h pt s icov).1]
  have rd : writtenFns (onto (read p m).program sc) none sc.d.site args = writtenFns sc none sc.d.site args := by
    simp only [writtenFns, read_onto look fmt sp h argCov]
  unfold initializerHead
  rw [onto_d, tc, fr, ex]
  simp only [rd]

/-- A kept const's written value reads alike. -/
theorem cvalue_onto {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ (fuel : Nat) (ts : List CVTok), (∀ t ∈ ts, t ∈ sc.d.cvalue) →
      cvalueOf (onto (read p m).program sc) ts fuel = cvalueOf sc ts fuel
  | 0, ts, _ => by cases ts <;> simp [cvalueOf]
  | _ + 1, [], _ => by simp [cvalueOf]
  | fuel + 1, tok :: rest, sub => by
    have start : StreamWithin sc.d.cvalue (some ([], rest)) := by
      intro vs r e
      cases e
      exact fun t ht => sub t (List.mem_cons_of_mem _ ht)
    have step : ∀ (a : Option (List CValue × List CVTok)), StreamWithin sc.d.cvalue a →
        (a.bind fun (vs, r) => (cvalueOf (onto (read p m).program sc) r fuel).map fun (v, r') => (vs ++ [v], r')) =
          (a.bind fun (vs, r) => (cvalueOf sc r fuel).map fun (v, r') => (vs ++ [v], r')) := by
      intro a ha
      cases a with
      | none => simp
      | some x =>
        obtain ⟨vs0, r1⟩ := x
        simp only [Option.bind_some]
        rw [cvalue_onto h fuel r1 (ha vs0 r1 rfl)]
    have stays : ∀ (a : Option (List CValue × List CVTok)), StreamWithin sc.d.cvalue a →
        StreamWithin sc.d.cvalue (a.bind fun (vs, r) => (cvalueOf sc r fuel).map fun (v, r') => (vs ++ [v], r')) := by
      intro a ha vs' r' e'
      cases a with
      | none => simp at e'
      | some x =>
        obtain ⟨vs0, r1⟩ := x
        simp only [Option.bind_some] at e'
        obtain ⟨⟨v1, r2⟩, h1, h2⟩ := Option.map_eq_some_iff.mp e'
        simp only [Prod.mk.injEq] at h2
        obtain ⟨-, rfl⟩ := h2
        exact fun t ht => ha vs0 r1 rfl t (cvalue_rest sc fuel r1 v1 _ h1 t ht)
    cases tok with
    | list n =>
      simp only [cvalueOf]
      congr 1
      exact foldl_inv (StreamWithin sc.d.cvalue) (fun a _ ha => step a ha) (fun a _ ha => stays a ha) _ _ start
    | construct q targs variant fields =>
      have mem : CVTok.construct q targs variant fields ∈ sc.d.cvalue := sub _ List.mem_cons_self
      have ic : initializerConstruction (onto (read p m).program sc) q targs variant fields =
          initializerConstruction sc q targs variant fields := by
        funext vs
        unfold initializerConstruction
        rw [head_onto look fmt sp h mem]
      simp only [cvalueOf]
      rw [ic]
      congr 1
      exact foldl_inv (StreamWithin sc.d.cvalue) (fun a _ ha => step a ha) (fun a _ ha => stays a ha) _ _ start
    | _ => simp only [cvalueOf]

end Reads

/-! ## A module's const program -/

/-- The const declarations among `decls`. -/
def constsOf (decls : List (FileId × DeclView)) : List (FileId × DeclView) :=
  decls.filter (·.2.kind == .constDecl)

/-- The const items of `consts` in the scopes of `q`, their IDENTs as
written. -/
def rawConsts (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (n : ModId)
    (consts : List (FileId × DeclView)) : List ConstItem :=
  consts.filterMap fun (f, d) =>
    let sc := NameScope.of pr l3 q n f d
    (cvalueOf sc d.cvalue (d.cvalue.length + 1)).map fun (v, _) =>
      ({ name := d.name, ty := elabTy! sc none d.constTy, value := v } : ConstItem)

/-- What the lookup of each IDENT of `consts` finds in the scopes of `q`. -/
def identsFound (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (n : ModId)
    (consts : List (FileId × DeclView)) : List (String × String × Except Miss Found) :=
  consts.flatMap fun (f, d) =>
    let sc := NameScope.of pr l3 q n f d
    (d.cvalue.filterMap fun | .ident x => some x | _ => none).map fun x =>
      (d.name, x, lookup sc (cvalueIdentUse x d.site))

/-- How module `n` spells each IDENT its lookups found. -/
def readsIn (n : ModId) (found : List (String × String × Except Miss Found)) :
    List ((String × String) × String) :=
  found.filterMap fun (c, x, r) =>
    match r with
    | .ok (.target (.decl (.decl k name) _) _) =>
      some ((c, x), if k == n then name else (Modules.DeclRef.decl k name).text)
    | _ => none

/-- The const another module's lookup found, read from `other`. -/
def seenIn (n : ModId) (other : ModId → ConstEnv) :
    String × String × Except Miss Found → Option (String × Ty × Owned)
  | (_, _, r) =>
    match r with
    | .ok (.target (.decl (.decl k name) _) _) =>
      if k == n then none
      else ((other k).find? (·.1 == name)).map fun (_, t, v) => ((Modules.DeclRef.decl k name).text, t, v)
    | _ => none

theorem program_items (q : Modules.Program) (n : ModId) (decls : List (FileId × DeclView))
    (other : ModId → ConstEnv) :
    (constProgramWith pr l3 q n decls other).items =
      (rawConsts pr l3 q n (constsOf decls)).map fun c =>
        { c with value := c.value.renameIdents fun x =>
            ((readsIn n (identsFound pr l3 q n (constsOf decls))).lookup (c.name, x)).getD x } := rfl

theorem program_visible (q : Modules.Program) (n : ModId) (decls : List (FileId × DeclView))
    (other : ModId → ConstEnv) :
    (constProgramWith pr l3 q n decls other).visible =
      (identsFound pr l3 q n (constsOf decls)).filterMap (seenIn n other) := rfl

theorem seen_eq {n : ModId} {o1 o2 : ModId → ConstEnv} (e : String × String × Except Miss Found)
    (h : ∀ k name d' cls, e.2.2 = .ok (.target (.decl (.decl k name) d') cls) → ¬ k = n → o1 k = o2 k) :
    seenIn n o1 e = seenIn n o2 e := by
  obtain ⟨c, x, r⟩ := e
  rcases r with miss | found
  · rfl
  · rcases found with l | ⟨t, cls⟩
    · rfl
    · rcases t with k | ⟨r, d'⟩ | ⟨r, d', v⟩ | ⟨nm, dom⟩
      · rfl
      · rcases r with ⟨k, name⟩ | nm
        · dsimp only [seenIn]
          by_cases hk : k = n
          · subst hk
            simp
          · rw [h k name d' cls rfl hk]
        · rfl
      · rfl
      · rfl

theorem scope_onto (q : Modules.Program) (n : ModId) (f : FileId) (d : DeclView) :
    NameScope.of pr l3 q n f d = onto q (NameScope.of pr l3 p n f d) := rfl

/-- A const's declared type is covered in its record. -/
theorem const_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ t ∈ sc.d.constTy, TokCov sc.f (p.view sc.f) t := by
  intro t ht
  have ne : sc.d.constTy.isEmpty = false := by
    cases hc : sc.d.constTy with
    | nil => rw [hc] at ht; cases ht
    | cons => rfl
  have hIF : ((none : Point), sc.d.constTy, sc.d.site) ∈
      (if sc.d.constTy.isEmpty then [] else [((none : Point), sc.d.constTy, sc.d.site)]) := by
    simp [ne]
  have mem : ((none : Point), sc.d.constTy, sc.d.site) ∈ rawItems sc.d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hIF)))))))
  exact kept_items fmt h _ _ _ mem t ht

/-- What the lookup of each IDENT of kept const declarations finds is the
same in both programs. -/
theorem found_agree (look : Lookups pr l3 p m) {n : ModId} {decls : List (FileId × DeclView)}
    (ret : ∀ x ∈ decls, retained p m n x.1 x.2) :
    identsFound pr l3 (read p m).program n (constsOf decls) = identsFound pr l3 p n (constsOf decls) := by
  have kept : ∀ x ∈ constsOf decls, retained p m n x.1 x.2 := fun x hx => ret x (List.mem_filter.mp hx).1
  unfold identsFound
  apply flatMap_mem
  intro x hx
  obtain ⟨f, d⟩ := x
  have hr := kept _ hx
  dsimp only
  apply List.map_congr_left
  intro y _
  try dsimp only
  rw [(look.names n f d hr).2.2.2.2 _ (single_name_covered (u := cvalueIdentUse y d.site) rfl)]

/-- A module's const program over kept declarations reads alike, its
other modules' consts taken from environments that agree on the modules
its lookups can find. -/
theorem program_agree (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    {n : ModId} {decls : List (FileId × DeclView)} (ret : ∀ x ∈ decls, retained p m n x.1 x.2)
    {oQ oP : ModId → ConstEnv} (other : ∀ k, (k = m ∨ k ∈ (read p m).interfaces) → oQ k = oP k) :
    (constProgramWith pr l3 (read p m).program n decls oQ).items =
      (constProgramWith pr l3 p n decls oP).items ∧
    (constProgramWith pr l3 (read p m).program n decls oQ).visible =
      (constProgramWith pr l3 p n decls oP).visible := by
  have kept : ∀ x ∈ constsOf decls, retained p m n x.1 x.2 := fun x hx => ret x (List.mem_filter.mp hx).1
  have hI : rawConsts pr l3 (read p m).program n (constsOf decls) = rawConsts pr l3 p n (constsOf decls) := by
    unfold rawConsts
    apply filterMap_mem
    intro x hx
    obtain ⟨f, d⟩ := x
    have kb : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, kept _ hx, rfl⟩
    dsimp only
    rw [scope_onto (p := p) (read p m).program n f d,
      cvalue_onto look fmt sp kb (d.cvalue.length + 1) d.cvalue (fun t ht => ht),
      tyOr_onto look fmt sp kb none (t := d.constTy) (const_cov fmt kb)]
  have hF := found_agree look ret
  refine ⟨?_, ?_⟩
  · rw [program_items, program_items, hI, hF]
  · rw [program_visible, program_visible, hF]
    apply filterMap_mem
    intro e he
    apply seen_eq
    intro k name d' cls hl _
    apply other
    unfold identsFound at he
    obtain ⟨⟨f, d⟩, hx, hy⟩ := List.mem_flatMap.mp he
    dsimp only at hy
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
    exact look.reached n f d (kept _ hx) _ (single_name_covered (u := cvalueIdentUse y d.site) rfl)
      k name d' cls hl

/-! ## The environments -/

theorem env_zero (q : Modules.Program) (inv : Inventory) (n : ModId) :
    interfaceConstEnv pr l3 q inv 0 n = [] := rfl

theorem env_succ (q : Modules.Program) (inv : Inventory) (d : Nat) (n : ModId) :
    interfaceConstEnv pr l3 q inv (d + 1) n =
      evalConsts inv (constProgramWith pr l3 q n (interfaceDecls q n) (interfaceConstEnv pr l3 q inv d)).visible
        (constProgramWith pr l3 q n (interfaceDecls q n) (interfaceConstEnv pr l3 q inv d)).items := rfl

theorem iface_decls_eq {q : Modules.Program} {n : ModId} (own : moduleDecls q n = moduleDecls p n)
    (bundle : q.isBundleModule n = p.isBundleModule n) : interfaceDecls q n = interfaceDecls p n := by
  unfold interfaceDecls Modules.inventory
  rw [own, bundle]

theorem iface_decls_own {n : ModId} {x : FileId × DeclView} (hx : x ∈ interfaceDecls p n) :
    x ∈ moduleDecls p n := by
  unfold interfaceDecls Modules.inventory at hx
  exact (List.mem_filter.mp (List.mem_filter.mp hx).1).1

/-- Every module a requested interface's const chain reaches gives the
same consts at each depth. -/
theorem env_agree (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    (inv : InventoryAgreement pr l3 p m) :
    ∀ (depth : Nat) (n : ModId), (n = m ∨ n ∈ (read p m).interfaces) →
      interfaceConstEnv pr l3 (read p m).program ((read p m).inventory pr l3) depth n =
        interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) depth n
  | 0, _, _ => by rw [env_zero, env_zero]
  | depth + 1, n, hn => by
    have decls : interfaceDecls (read p m).program n = interfaceDecls p n := by
      rcases hn with e | hi
      · rw [e]
        exact iface_decls_eq look.own ((readData p m).bundleModuleEq m)
      · exact (look.foreign n hi).2
    have ret : ∀ x ∈ interfaceDecls p n, retained p m n x.1 x.2 := by
      intro x hx
      rcases hn with e | hi
      · rw [e] at hx
        exact .inl ⟨e, iface_decls_own hx⟩
      · exact .inr ⟨hi, hx⟩
    rw [env_succ, env_succ, decls]
    obtain ⟨hi, hv⟩ := program_agree look fmt sp ret
      (oQ := interfaceConstEnv pr l3 (read p m).program ((read p m).inventory pr l3) depth)
      (oP := interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) depth)
      (fun k hk => env_agree look fmt sp inv depth k hk)
    rw [hi, hv]
    exact consts_eq inv fun c hc => inv.items n hn _ c hc

theorem environments (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    (inv : InventoryAgreement pr l3 p m) : Environments pr l3 p m := by
  show ∀ n ∈ (read p m).interfaces,
    interfaceConstEnv pr l3 (read p m).program ((read p m).inventory pr l3) (interfaceDepth (read p m).program) n =
      interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p) n
  intro n hn
  rw [depthEq]
  exact env_agree look fmt sp inv _ n (.inr hn)

end Kernel.L3.ModuleInput

namespace Kernel

theorem moduleEnvironmentSources : ModuleEnvironmentSources :=
  fun _ _ _ _ hc _ hm look _ inv =>
    L3.ModuleInput.environments look hc.source (L3.ModuleInput.supply hc.source hm) inv

end Kernel
