module

public import Whitefoot.TypeProof.InputGroups
public import Whitefoot.TypeProof.ArgumentResolution

/-! # What an argument expansion's elements satisfy (#1560, #1660)

An expanded written list holds the types its items elaborate to, the
forwarded binders of an introduction and the application types of the
bindings it names. A binding that a covered group use of a retained
declaration names is read in a retained scope, whose application types
are known. Its entries add no type of their own beyond the member
positions of other such bindings. The memo keeps each published
expansion of a binding read in a retained scope known.

The induction over the expansion functions is stated once, for a predicate
`K` on argument lists that holds of a list when it holds of each element and
of the elements an expansion makes (`Carried`). Known types are one instance
(`known_carried`), and references to functions of retained records another
(`fns_carried` in `InputArgumentRefine`). -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open ModuleTables (Known known_param)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Known expansions -/

/-- The types of an expanded list are known. -/
def XKnown (key : DeclId → Prop) (xs : List XArg) : Prop := ∀ t ∈ XArg.types xs, Known key t

section
variable {key : DeclId → Prop}

theorem XKnown.intro {xs : List XArg} (h : ∀ t, XArg.ty t ∈ xs → Known key t) : XKnown key xs := by
  intro t ht
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp ht
  cases x with
  | ty u =>
    have same : u = t := by simpa using e
    subst same
    exact h _ hx
  | _ => simp at e

theorem XKnown.of_mem {xs : List XArg} (h : XKnown key xs) {t : Ty} (hx : XArg.ty t ∈ xs) :
    Known key t :=
  h t (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)

/-- A list without types is known. -/
theorem XKnown.untyped {xs : List XArg} (h : ∀ t, XArg.ty t ∉ xs) : XKnown key xs :=
  XKnown.intro fun t ht => (h t ht).elim

theorem XKnown.nil : XKnown key [] := XKnown.untyped fun _ h => nomatch h

theorem XKnown.cons {x : XArg} {xs : List XArg} (hx : ∀ t, x = .ty t → Known key t)
    (h : XKnown key xs) : XKnown key (x :: xs) :=
  XKnown.intro fun t ht => (List.mem_cons.mp ht).elim (fun e => hx t e.symm) h.of_mem

theorem XKnown.single {t : Ty} (h : Known key t) : XKnown key [.ty t] :=
  XKnown.cons (fun _ e => by cases e; exact h) XKnown.nil

theorem forwarded_known {sc : NameScope} {gi : Nat} {g : Modules.Generic} :
    XKnown key (forwardedArgs sc gi g) := by
  refine XKnown.intro fun t ht => ?_
  unfold forwardedArgs at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨b, _, e⟩ := List.mem_map.mp h
    split at e
    · cases e
      exact known_param _
    · cases e
  · obtain ⟨⟨k, n⟩, _, e⟩ := List.mem_filterMap.mp h
    dsimp only at e
    split at e <;> cases e

theorem marked_known {r : DeclRef} {es : List XArg} (h : XKnown key es) :
    XKnown key (markEntries r es) := by
  refine XKnown.intro fun t ht => ?_
  unfold markEntries at ht
  obtain ⟨⟨j, x⟩, hx, e⟩ := List.mem_map.mp ht
  have mem : x ∈ es := (List.of_mem_zip hx).2
  cases x with
  | ty u =>
    have same : u = t := by simpa using e
    subst same
    exact h.of_mem mem
  | entry f args origin => cases origin <;> simp at e
  | _ => simp at e

end

/-! ## Bindings read in retained scopes -/

/-- A scope of the original program. -/
def Base (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop :=
  sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p

/-- A binding whose source scope, if any, is retained. -/
def GoodKey (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (r : DeclRef)
    (b : DeclView) : Prop :=
  ∀ src, (declSource p r b).map (fun x => NameScope.of pr l3 p x.1 x.2 b) = some src →
    Good pr l3 p m src

theorem scope_eq {sc : NameScope} (hb : Base pr l3 p sc) (r : DeclRef) (b : DeclView) :
    scopeOf sc r b = (declSource p r b).map (fun x => NameScope.of pr l3 p x.1 x.2 b) := by
  obtain ⟨e1, e2, e3⟩ := hb
  unfold scopeOf
  rw [e1, e2, e3]

theorem good_base {sc : NameScope} (G : Good pr l3 p m sc) : Base pr l3 p sc := by
  obtain ⟨n, f, d, _, rfl⟩ := G
  exact ⟨rfl, rfl, rfl⟩

theorem scope_base {sc src : NameScope} (hb : Base pr l3 p sc) {r : DeclRef} {b : DeclView}
    (hs : scopeOf sc r b = some src) : Base pr l3 p src := by
  rw [scope_eq hb] at hs
  cases h : declSource p r b with
  | none => rw [h] at hs; cases hs
  | some x =>
    rw [h] at hs
    cases hs
    exact ⟨rfl, rfl, rfl⟩

theorem scope_decl {sc src : NameScope} {r : DeclRef} {b : DeclView}
    (hs : scopeOf sc r b = some src) : src.d = b := by
  unfold scopeOf at hs
  cases h : declSource sc.p r b with
  | none => rw [h] at hs; cases hs
  | some x =>
    obtain ⟨m', f'⟩ := x
    rw [h] at hs
    cases hs
    rfl

theorem option_map_some {α β : Type} {f : α → β} {x : Option α} {y : β} (h : x.map f = some y) :
    ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- `K` holds of every published expansion of a binding read in a retained
scope. -/
def MemoCarries (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (memo : BindingMemo) : Prop :=
  ∀ r b xs, (BindingKey.mk r b, some xs) ∈ memo → GoodKey pr l3 p m r b → K xs

/-- A computation keeps `MemoCarries` and gives a result satisfying `R`. -/
def KeepsAll (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) {α : Type} (x : StateM BindingMemo α) (R : α → Prop) : Prop :=
  ∀ memo, MemoCarries pr l3 p m K memo → MemoCarries pr l3 p m K (x.run memo).2 ∧ R (x.run memo).1

/-- Every published expansion of a binding read in a retained scope is known. -/
abbrev MemoKnown (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (memo : BindingMemo) : Prop :=
  MemoCarries pr l3 p m (XKnown (key p m)) memo

/-- A computation keeps the memo known and gives a result satisfying `R`. -/
abbrev Keeps (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) {α : Type}
    (x : StateM BindingMemo α) (R : α → Prop) : Prop :=
  KeepsAll pr l3 p m (XKnown (key p m)) x R

variable {K : List XArg → Prop}

theorem keeps_pure {α : Type} {a : α} {R : α → Prop} (h : R a) : KeepsAll pr l3 p m K (pure a) R :=
  fun _ hm => ⟨hm, h⟩

theorem keeps_bind {α β : Type} {x : StateM BindingMemo α} {f : α → StateM BindingMemo β}
    {S : α → Prop} {R : β → Prop} (hx : KeepsAll pr l3 p m K x S)
    (hf : ∀ a, S a → KeepsAll pr l3 p m K (f a) R) :
    KeepsAll pr l3 p m K (x >>= f) R := by
  intro memo hm
  have h1 := hx memo hm
  exact hf _ h1.2 _ h1.1

theorem keeps_weaken {α : Type} {x : StateM BindingMemo α} {S R : α → Prop}
    (hx : KeepsAll pr l3 p m K x S) (h : ∀ a, S a → R a) : KeepsAll pr l3 p m K x R := fun memo hm =>
  let h1 := hx memo hm
  ⟨h1.1, h _ h1.2⟩

theorem keeps_get :
    KeepsAll pr l3 p m K (get : StateM BindingMemo BindingMemo) (MemoCarries pr l3 p m K) :=
  fun _ h => ⟨h, h⟩

theorem keeps_mapM {β γ : Type} {f : β → StateM BindingMemo γ} {R : β → γ → Prop} :
    ∀ ts : List β, (∀ t ∈ ts, KeepsAll pr l3 p m K (f t) (R t)) →
      KeepsAll pr l3 p m K (ts.mapM f) (fun rs => ∀ r ∈ rs, ∃ t ∈ ts, R t r)
  | [], _ => by
    rw [List.mapM_nil]
    exact keeps_pure fun _ hr => nomatch hr
  | t :: ts, h => by
    rw [List.mapM_cons]
    refine keeps_bind (h t List.mem_cons_self) fun r hr => ?_
    refine keeps_bind (keeps_mapM ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) fun rs hrs => ?_
    refine keeps_pure fun r' hr' => ?_
    rcases List.mem_cons.mp hr' with e | e
    · subst e
      exact ⟨t, List.mem_cons_self, hr⟩
    · obtain ⟨t', ht', h'⟩ := hrs r' e
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem lookup_eq_mem {k : BindingKey} {v : Option (List XArg)} :
    ∀ {l : BindingMemo}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, w) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      have same : k = a := by simpa using e
      subst same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_eq_mem h)

/-- What a binding's expansion gives: a list `K` holds of when it is read in a
retained scope. -/
def BindsOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (r : DeclRef)
    (b : DeclView) (res : Option (List XArg)) : Prop :=
  GoodKey pr l3 p m r b → ∀ xs, res = some xs → K xs

theorem keeps_read {r : DeclRef} {b : DeclView} {read : Unit → StateM BindingMemo (Option (List XArg))}
    (h : KeepsAll pr l3 p m K (read ()) (BindsOK pr l3 p m K r b)) :
    KeepsAll pr l3 p m K (readBinding ⟨r, b⟩ read) (BindsOK pr l3 p m K r b) := by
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
    have hm1 : MemoCarries pr l3 p m K memo1 := by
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

/-! ## The four expansion functions at one depth -/

def BAOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ r b, KeepsAll pr l3 p m K (bindingArgsAt n sc r b) (BindsOK pr l3 p m K r b)

/-- An item's expansion in a retained scope: `K` holds of it when its tokens
are covered and `K` holds of its elaborations. -/
def ItemOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (sc : NameScope)
    (pt : Point) (site : Site) (t : TyW) (res : Except (Option Modules.Rejection) (List XArg)) : Prop :=
  Good pr l3 p m sc → (∀ tok ∈ t, Covered sc tok) →
    (∀ ty, elabTy sc pt site t = .ok ty → K [.ty ty]) → ∀ xs, res = .ok xs → K xs

def EIOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site t,
    KeepsAll pr l3 p m K (expandItemAt n sc pt site t) (ItemOK pr l3 p m K sc pt site t)

def ListOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (sc : NameScope)
    (pt : Point) (site : Site) (items : List TyW) (res : Option (List XArg) × List Modules.Rejection) :
    Prop :=
  Good pr l3 p m sc → (∀ t ∈ items, ∀ tok ∈ t, Covered sc tok) →
    (∀ t ∈ items, ∀ ty, elabTy sc pt site t = .ok ty → K [.ty ty]) →
    ∀ xs, res.1 = some xs → K xs

def EAOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site items,
    KeepsAll pr l3 p m K (expandArgsAt n sc pt site items) (ListOK pr l3 p m K sc pt site items)

/-- The raw functions of an expanded list are covered uses of the scope. -/
def RawCov (sc : NameScope) (xs : List XArg) : Prop :=
  ∀ q items, XArg.raw q items ∈ xs →
    SourceRecord.roleCovered sc.f (sc.p.view sc.f) (fnArgNameUse q none default) = true

def ResOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (sc : NameScope)
    (xs : List XArg) (res : Option (List XArg)) : Prop :=
  Good pr l3 p m sc → RawCov sc xs → K xs → ∀ ys, res = some ys → K ys

def RFOK (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) (n : Nat) : Prop :=
  ∀ sc, Base pr l3 p sc → ∀ pt site fuel xs,
    KeepsAll pr l3 p m K (resolveFnsAt n sc pt site fuel xs) (ResOK pr l3 p m K sc xs)

variable {u0 : Modules.BoundUnit}

/-- A predicate on argument lists that an expansion in retained scopes
carries: it is a predicate of the elements, and it holds of each element an
expansion makes besides an elaborated type. -/
structure Carried (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (K : List XArg → Prop) : Prop where
  each : ∀ xs, K xs ↔ ∀ x ∈ xs, K [x]
  const : ∀ a, K [.c a]
  formal : ∀ k, K [.formal k]
  raw : ∀ q items, K [.raw q items]
  forwarded : ∀ (sc : NameScope) (gi : Nat) (g : Modules.Generic), K (forwardedArgs sc gi g)
  marked : ∀ (r : DeclRef) (es : List XArg), K es → K (markEntries r es)
  /-- The application arguments of a binding read in a retained scope. -/
  applied : ∀ (sc : NameScope) (app : List XArg), Good pr l3 p m sc →
    bindingApplication sc sc.d = some app → K app
  /-- The ordinary function a covered raw function names. -/
  source : ∀ (sc : NameScope) (q : Modules.Path) (pt : Point) (site : Site) (target : FnArgTarget)
    (r : DeclRef), Good pr l3 p m sc →
    SourceRecord.roleCovered sc.f (sc.p.view sc.f) (fnArgNameUse q none default) = true →
    fnArgTarget sc q pt site = .ok target → target.ordinaryRef = some r →
    ∀ args, K [.entry r args none]

namespace Carried

theorem nil (F : Carried pr l3 p m K) : K [] := (F.each _).mpr fun _ h => nomatch h

theorem of_mem (F : Carried pr l3 p m K) {xs : List XArg} (h : K xs) {x : XArg} (hx : x ∈ xs) : K [x] :=
  (F.each _).mp h x hx

theorem cons (F : Carried pr l3 p m K) {x : XArg} {xs : List XArg} (hx : K [x]) (h : K xs) :
    K (x :: xs) :=
  (F.each _).mpr fun y hy => by
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]
      exact hx
    · exact F.of_mem h hy

theorem tail (F : Carried pr l3 p m K) {x : XArg} {xs : List XArg} (h : K (x :: xs)) : K xs :=
  (F.each _).mpr fun _ hy => F.of_mem h (List.mem_cons_of_mem _ hy)

theorem append (F : Carried pr l3 p m K) {xs ys : List XArg} (a : K xs) (b : K ys) : K (xs ++ ys) :=
  (F.each _).mpr fun _ hy => (List.mem_append.mp hy).elim (F.of_mem a) (F.of_mem b)

theorem flatten (F : Carried pr l3 p m K) {gs : List (List XArg)} (h : ∀ g ∈ gs, K g) : K gs.flatten :=
  (F.each _).mpr fun _ hy =>
    let ⟨g, hg, hx⟩ := List.mem_flatten.mp hy
    F.of_mem (h g hg) hx

end Carried

theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error => cases h
  | ok b => cases h; rfl

theorem mapM_toOption {ε α : Type} :
    ∀ {rs : List (Except ε α)} {gs : List α}, rs.mapM Except.toOption = some gs →
      ∀ g ∈ gs, Except.ok g ∈ rs
  | [], gs, h => by
    rw [List.mapM_nil] at h
    cases h
    intro g hg
    cases hg
  | r :: rs, gs, h => by
    rw [List.mapM_cons] at h
    cases r with
    | error e => cases h
    | ok a =>
      cases h' : rs.mapM Except.toOption with
      | none =>
        rw [h'] at h
        cases h
      | some gs' =>
        rw [h'] at h
        cases h
        intro g hg
        rcases List.mem_cons.mp hg with e | e
        · subst e
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mapM_toOption h' g e)

/-- An item's expansion at one depth, given the bindings' at that depth. -/
theorem item_ok (F : Carried pr l3 p m K) (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : Nat}
    (ba : BAOK pr l3 p m K n) : EIOK pr l3 p m K n := by
  intro sc hb pt site t
  unfold expandItemAt expandItemWith
  try dsimp only
  split
  · exact keeps_pure fun _ _ _ xs hx => by
      obtain ⟨a, _, rfl⟩ := map_ok hx
      exact F.const a
  · split
    · split
      · split
        · exact keeps_pure fun _ _ _ xs hx => by cases hx
        · exact keeps_pure fun _ _ _ xs hx => by
            cases hx
            exact F.formal _
      · split
        · exact keeps_pure fun _ _ _ xs hx => by
            cases hx
            exact F.raw _ _
        · exact keeps_pure fun _ _ _ xs hx => by cases hx
    · exact keeps_pure fun _ _ _ xs hx => by cases hx
  · split
    · rename_i r b hg
      split
      · exact keeps_pure fun _ _ _ xs hx => by cases hx
      · refine keeps_bind (ba sc hb r b) fun res hres => ?_
        split
        · refine keeps_pure fun G cov _ ys hy => ?_
          cases hy
          refine hres ?_ _ (by first | rfl | assumption)
          intro src hs
          rw [← scope_eq hb] at hs
          exact bind_good C L G (cov _ List.mem_cons_self) hg hs
        · exact keeps_pure fun _ _ _ xs hx => by cases hx
    · split
      · split
        · exact keeps_pure fun _ _ _ xs hx => by
            cases hx
            exact F.forwarded _ _ _
        · exact keeps_pure fun _ _ _ xs hx => by cases hx
      · exact keeps_pure fun _ _ _ xs hx => by cases hx
    · refine keeps_pure fun _ _ el xs hx => ?_
      obtain ⟨a, ha, rfl⟩ := map_ok hx
      exact el a ha
  · refine keeps_pure fun _ _ el xs hx => ?_
    obtain ⟨a, ha, rfl⟩ := map_ok hx
    exact el a ha

/-- A list's expansion at one depth, given its items'. -/
theorem list_ok (F : Carried pr l3 p m K) {n : Nat} (ei : EIOK pr l3 p m K n) : EAOK pr l3 p m K n := by
  intro sc hb pt site items
  rw [expandArgsAt_eq]
  refine keeps_bind (keeps_mapM (R := ItemOK pr l3 p m K sc pt site) items
    fun t _ => ei sc hb pt site t) fun rs hrs => ?_
  refine keeps_pure fun G cov el xs hx => ?_
  obtain ⟨gs, hgs, rfl⟩ := option_map_some hx
  refine F.flatten fun g hg => ?_
  obtain ⟨t, ht, ok⟩ := hrs _ (mapM_toOption hgs g hg)
  exact ok G (cov t ht) (el t ht) g rfl

/-! ## Resolving raw functions -/

theorem member_mem {b : DeclView} {j : Nat} {xs : List XArg} {x : XArg}
    (h : bindingMemberArg b j xs = some x) : x ∈ xs := by
  unfold bindingMemberArg at h
  exact List.mem_of_getElem? h

/-- A member target of a covered raw function in a retained scope names a
binding read in a retained scope. -/
theorem member_good (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {sc : NameScope}
    (G : Good pr l3 p m sc) {q : Modules.Path} {pt : Point} {site : Site} {r : DeclRef} {b : DeclView}
    {j : Nat} (ht : fnArgTarget sc q pt site = .ok (.member r b j))
    (cov : SourceRecord.roleCovered sc.f (sc.p.view sc.f) (fnArgNameUse q none default) = true) :
    GoodKey pr l3 p m r b := by
  have hg : fnArgGroup sc q pt site = some (.binding r b) := fnArgTarget_origin ht
  unfold fnArgGroup at hg
  cases hq : q.memberQualifier? with
  | none =>
    rw [hq] at hg
    cases hg
  | some g =>
    rw [hq] at hg
    have hg' : groupTarget sc pt site g = some (.binding r b) := hg
    have cov' : Covered sc (.name g 0) := by
      show SourceRecord.roleCovered sc.f (sc.p.view sc.f) (typeNameUse g none default) = true
      simp only [fnArgNameUse, hq] at cov
      exact cov
    intro src hs
    rw [← scope_eq (good_base G)] at hs
    exact bind_good C L G cov' hg' hs

/-- An element kept as it is. -/
theorem plain (F : Carried pr l3 p m K) {sc : NameScope} {x : XArg} {rest : List XArg}
    {k : StateM BindingMemo (Option (List XArg))}
    (ih : KeepsAll pr l3 p m K k (ResOK pr l3 p m K sc rest)) :
    KeepsAll pr l3 p m K (k >>= fun more => pure (more.map (x :: ·)))
      (ResOK pr l3 p m K sc (x :: rest)) := by
  refine keeps_bind ih fun more hm => keeps_pure fun G cov kn ys hy => ?_
  obtain ⟨zs, hz, rfl⟩ := option_map_some hy
  have rest_cov : RawCov sc rest := fun q items h => cov q items (List.mem_cons_of_mem _ h)
  exact F.cons (F.of_mem kn List.mem_cons_self) (hm G rest_cov (F.tail kn) zs hz)

/-- A resolved raw element before a resolved rest. -/
theorem raw_tail (F : Carried pr l3 p m K) {sc : NameScope} {q : Modules.Path}
    {items : List Modules.TyW} {rest : List XArg} {a : XArg} {more : List XArg}
    (hmore : ResOK pr l3 p m K sc rest (some more))
    (ha : Good pr l3 p m sc → RawCov sc (.raw q items :: rest) → K [a]) :
    ResOK pr l3 p m K sc (.raw q items :: rest) (some (a :: more)) := by
  intro G cov kn ys hy
  cases hy
  have rest_cov : RawCov sc rest := fun q' items' h => cov q' items' (List.mem_cons_of_mem _ h)
  exact F.cons (ha G cov) (hmore G rest_cov (F.tail kn) more rfl)

theorem resolve_ok (F : Carried pr l3 p m K) (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : Nat}
    (ba : BAOK pr l3 p m K n) (ea : EAOK pr l3 p m K n) : RFOK pr l3 p m K n := by
  intro sc hb pt site fuel
  induction fuel with
  | zero =>
    intro xs
    induction xs with
    | nil =>
      simp only [resolveFnsAt_nil]
      exact keeps_pure fun _ _ _ ys hy => by cases hy; exact F.nil
    | cons x rest ih =>
      cases x with
      | raw q items =>
        simp only [resolveFnsAt_cons]
        exact keeps_pure fun _ _ _ ys hy => by cases hy
      | _ =>
        simp only [resolveFnsAt_cons]
        exact plain F ih
  | succ f ihf =>
    intro xs
    induction xs with
    | nil =>
      simp only [resolveFnsAt_nil]
      exact keeps_pure fun _ _ _ ys hy => by cases hy; exact F.nil
    | cons x rest ih =>
      cases x with
      | raw q items =>
        simp only [resolveFnsAt_cons]
        split
        · rename_i target ht
          split
          · exact keeps_pure fun _ _ _ ys hy => by cases hy
          · cases target with
            | member r b j =>
              dsimp only
              refine keeps_bind (ba sc hb r b) fun res hres => ?_
              cases res with
              | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
              | some xs =>
                refine keeps_bind (keeps_pure (R := fun a => a = bindingMemberArg b j xs) rfl)
                  fun arg harg => ?_
                cases arg with
                | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
                | some a =>
                  refine keeps_bind ih fun more hmore => ?_
                  cases more with
                  | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
                  | some more =>
                    refine keeps_pure (raw_tail F hmore fun G cov => ?_)
                    have good := member_good C L G ht (cov q items List.mem_cons_self)
                    exact F.of_mem (hres good xs rfl) (member_mem harg.symm)
            | formal k =>
              dsimp only
              refine keeps_bind (keeps_pure (R := fun a => a = some (XArg.formal k)) rfl)
                fun arg harg => ?_
              subst harg
              refine keeps_bind ih fun more hmore => ?_
              cases more with
              | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
              | some more => exact keeps_pure (raw_tail F hmore fun _ _ => F.formal _)
            | _ =>
              simp only [FnArgTarget.ordinaryRef]
              refine keeps_bind (keeps_weaken (ea sc hb pt site items) fun _ _ => True.intro)
                fun out _ => ?_
              obtain ⟨o, rs⟩ := out
              cases o with
              | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
              | some xs =>
                refine keeps_bind (keeps_weaken (ihf _) fun _ _ => True.intro) fun res _ => ?_
                cases res with
                | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
                | some args =>
                  refine keeps_bind (keeps_pure (R := fun a => ∀ x, a = some x →
                      Good pr l3 p m sc → RawCov sc (.raw q items :: rest) → K [x])
                    fun x hx G cov => by
                      cases hx
                      exact F.source sc q pt site _ _ G (cov q items List.mem_cons_self) ht rfl args)
                    fun arg harg => ?_
                  cases arg with
                  | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
                  | some a =>
                    refine keeps_bind ih fun more hmore => ?_
                    cases more with
                    | none => exact keeps_pure fun _ _ _ ys hy => by cases hy
                    | some more =>
                      exact keeps_pure (raw_tail F hmore (harg a rfl))
        · exact keeps_pure fun _ _ _ ys hy => by cases hy
      | _ =>
        simp only [resolveFnsAt_cons]
        exact plain F ih

/-! ## A binding's entries -/

/-- Each position an entry's item gives: a function parameter or the
entry's raw function. -/
def EntryShape (b : DeclView) (xs : List XArg) : Prop :=
  ∀ x ∈ xs, (∃ k, x = .formal k) ∨ ∃ e ∈ b.entries, ∃ items, x = .raw e.fn items

theorem entry_item {n : Nat} {sc : NameScope} {pt : Point} {site : Site} {b : DeclView}
    {e : Modules.BindEntry} (he : e ∈ b.entries) :
    KeepsAll pr l3 p m K (expandItemAt n sc pt site (entryItem e))
      (fun res => ∀ xs, res = .ok xs → EntryShape b xs) := by
  unfold entryItem
  split
  case isFalse =>
    unfold expandItemAt expandItemWith
    refine keeps_pure fun xs hx => ?_
    first
      | (simp [elab_nil, Except.map] at hx; done)
      | (rw [elab_nil] at hx; cases hx)
  simp only [entryStream, expandItemAt, expandItemWith]
  split
  · split
    · split
      · exact keeps_pure fun xs hx => by cases hx
      · refine keeps_pure fun xs hx => ?_
        cases hx
        intro x hx'
        rcases List.mem_singleton.mp hx' with rfl
        exact .inl ⟨_, rfl⟩
    · split
      · refine keeps_pure fun xs hx => ?_
        cases hx
        intro x hx'
        rcases List.mem_singleton.mp hx' with rfl
        exact .inr ⟨e, he, _, rfl⟩
      · exact keeps_pure fun xs hx => by cases hx
  · exact keeps_pure fun xs hx => by cases hx

/-- A list of a binding's entry items. -/
theorem entries_ok {n : Nat} {sc : NameScope} {pt : Point} {site : Site} {b : DeclView}
    (items : List TyW) (hitems : ∀ t ∈ items, ∃ e ∈ b.entries, t = entryItem e) :
    KeepsAll pr l3 p m K (expandArgsAt n sc pt site items)
      (fun out => ∀ xs, out.1 = some xs → EntryShape b xs) := by
  rw [expandArgsAt_eq]
  refine keeps_bind (keeps_mapM (R := fun _ res => ∀ xs, res = .ok xs → EntryShape b xs) items
    fun t ht => ?_) fun rs hrs => ?_
  · obtain ⟨e, he, rfl⟩ := hitems t ht
    exact entry_item he
  · refine keeps_pure fun xs hx => ?_
    obtain ⟨gs, hgs, rfl⟩ := option_map_some hx
    intro x hx'
    obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx'
    obtain ⟨_, _, ok⟩ := hrs _ (mapM_toOption hgs g hg)
    exact ok g rfl x hxg

theorem entries_cov (C : Checked pr l3 p u0) {sc : NameScope} (G : Good pr l3 p m sc)
    {xs : List XArg} (h : EntryShape sc.d xs) : RawCov sc xs := by
  obtain ⟨hd, _⟩ := good_decl G
  have hp : sc.p = p := (good_base G).2.2
  have all := C.source.paths sc.f sc.d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  intro q items hx
  rcases h _ hx with ⟨k, e⟩ | ⟨e, he, items', e'⟩
  · cases e
  · cases e'
    rw [hp]
    exact List.all_eq_true.mp all.2.2.1 e he

theorem entries_hold (F : Carried pr l3 p m K) {b : DeclView} {xs : List XArg} (h : EntryShape b xs) :
    K xs :=
  (F.each _).mpr fun x hx => by
    rcases h x hx with ⟨k, rfl⟩ | ⟨e, _, items, rfl⟩
    · exact F.formal k
    · exact F.raw e.fn items

/-! ## Bindings -/

theorem bind_zero : BAOK pr l3 p m K 0 := by
  intro sc hb r b
  simp only [bindingArgsAt]
  exact keeps_pure fun _ xs hx => by cases hx

theorem bind_ok (F : Carried pr l3 p m K) (C : Checked pr l3 p u0) {d : Nat}
    (rf : RFOK pr l3 p m K d) : BAOK pr l3 p m K (d + 1) := by
  intro sc hb r b
  rw [bindingArgsAt_succ]
  refine keeps_read ?_
  dsimp only
  split
  · exact keeps_pure fun _ xs hx => by cases hx
  · rename_i bsc hs
    have bb : Base pr l3 p bsc := scope_base hb hs
    split
    · split
      case h_2 => exact keeps_pure fun _ ys hy => by cases hy
      rename_i app happ
      refine keeps_bind (entries_ok (b := b) _ fun t ht => ?_) fun out hout => ?_
      · obtain ⟨e, he, e'⟩ := List.mem_map.mp ht
        exact ⟨e, he, e'.symm⟩
      split
      · rename_i xs _
        refine keeps_bind (rf bsc bb none b.site _ _) fun res hres => ?_
        split
        · refine keeps_pure fun good ys hy => ?_
          cases hy
          have G : Good pr l3 p m bsc := good bsc ((scope_eq hb r b).symm.trans hs)
          have shape : EntryShape bsc.d xs := by
            rw [scope_decl hs]
            exact hout xs (by first | rfl | assumption)
          exact F.append (F.applied bsc app G (by rw [scope_decl hs]; assumption))
            (F.marked r _ (hres G (entries_cov C G shape) (entries_hold F shape) _
              (by first | rfl | assumption)))
        · exact keeps_pure fun _ ys hy => by cases hy
      · exact keeps_pure fun _ ys hy => by cases hy
    · exact keeps_pure fun _ ys hy => by cases hy

/-- The four expansion functions carry `K` at every depth. -/
theorem carried_ok (F : Carried pr l3 p m K) (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) :
    ∀ n, BAOK pr l3 p m K n ∧ EAOK pr l3 p m K n ∧ RFOK pr l3 p m K n
  | 0 =>
    have ba := bind_zero
    have ea := list_ok F (item_ok F C L ba)
    ⟨ba, ea, resolve_ok F C L ba ea⟩
  | n + 1 =>
    have ba := bind_ok F C (carried_ok F C L n).2.2
    have ea := list_ok F (item_ok F C L ba)
    ⟨ba, ea, resolve_ok F C L ba ea⟩

/-! ## Known types are carried -/

theorem known_carried (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) :
    Carried pr l3 p m (XKnown (key p m)) where
  each xs := by
    constructor
    · intro h x hx
      refine XKnown.intro fun t ht => h.of_mem ?_
      rw [List.mem_singleton.mp ht]
      exact hx
    · exact fun h => XKnown.intro fun t ht => (h _ ht).of_mem List.mem_cons_self
  const _ := XKnown.untyped fun _ h => by simp at h
  formal _ := XKnown.untyped fun _ h => by simp at h
  raw _ _ := XKnown.untyped fun _ h => by simp at h
  forwarded _ _ _ := forwarded_known
  marked _ _ h := marked_known h
  applied _ _ G h := XKnown.intro (application_known C L G h)
  source _ _ _ _ _ _ _ _ _ _ _ := XKnown.untyped fun _ h => by simp at h

theorem expand_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (n : Nat) :
    BAOK pr l3 p m (XKnown (key p m)) n ∧ EAOK pr l3 p m (XKnown (key p m)) n ∧
      RFOK pr l3 p m (XKnown (key p m)) n :=
  carried_ok (known_carried C L) C L n

/-! ## Covered token lists at every depth and memo -/

/-- An item's expansion from covered tokens of a retained declaration's
scope, at every depth and from every known memo, keeps the memo known
and gives known types. -/
theorem covered_item_keeps (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId}
    {f : FileId} {d : DeclView} (h : retained p m n f d) (depth : Nat) {pt : Point} {site : Site}
    {t : TyW} (cov : ∀ tok ∈ t, Covered (NameScope.of pr l3 p n f d) tok) :
    Keeps pr l3 p m (expandItemAt depth (NameScope.of pr l3 p n f d) pt site t)
      (fun res => ∀ xs, res = .ok xs → XKnown (key p m) xs) := by
  have G : Good pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  exact keeps_weaken (item_ok (known_carried C L) C L (expand_ok C L depth).1 _ (good_base G) pt site t)
    fun _ ok => ok G cov fun _ e => XKnown.single (covered_written_known C L h cov e)

/-- A list's expansion from covered tokens of a retained declaration's
scope, at every depth and from every known memo, keeps the memo known
and gives known types. -/
theorem covered_args_keeps (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId}
    {f : FileId} {d : DeclView} (h : retained p m n f d) (depth : Nat) {pt : Point} {site : Site}
    {items : List TyW} (cov : ∀ t ∈ items, ∀ tok ∈ t, Covered (NameScope.of pr l3 p n f d) tok) :
    Keeps pr l3 p m (expandArgsAt depth (NameScope.of pr l3 p n f d) pt site items)
      (fun res => ∀ xs, res.1 = some xs → XKnown (key p m) xs) := by
  have G : Good pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  exact keeps_weaken ((expand_ok C L depth).2.1 _ (good_base G) pt site items)
    fun _ ok => ok G cov fun t ht _ e =>
      XKnown.single (covered_written_known C L h (cov t ht) e)

/-- A covered argument list of a retained declaration expands to known
types in the original program. -/
theorem covered_expanded_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId}
    {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {site : Site} {items : List TyW}
    (cov : ∀ t ∈ items, ∀ tok ∈ t, Covered (NameScope.of pr l3 p n f d) tok) :
    ∀ xs, (expandArgs (NameScope.of pr l3 p n f d) pt site items).1 = some xs →
      XKnown (key p m) xs :=
  ((covered_args_keeps C L h (L3.FullArguments.bound p + 1) cov) [] (fun _ _ _ h _ => nomatch h)).2

/-- The arguments whose bounds a covered list is judged by have known types. -/
theorem judged_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId}
    {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {site : Site} {items : List TyW}
    (cov : ∀ t ∈ items, ∀ tok ∈ t, Covered (NameScope.of pr l3 p n f d) tok) :
    ∀ xs, judgedArgs (NameScope.of pr l3 p n f d) pt site items = some xs → XKnown (key p m) xs := by
  intro xs hx
  unfold judgedArgs at hx
  split at hx
  · rename_i ys whole
    cases hx
    exact covered_expanded_known C L h cov _ whole
  · obtain ⟨yss, all, rfl⟩ := Option.map_eq_some_iff.mp hx
    refine XKnown.intro fun t ht => ?_
    obtain ⟨ys, hys, inner⟩ := List.mem_flatten.mp ht
    obtain ⟨o, ho, e⟩ := InputTyping.mapM_mem all ys hys
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
    change judgedItem (NameScope.of pr l3 p n f d) pt site w = some ys at e
    unfold judgedItem at e
    split at e
    · rename_i zs one
      cases e
      refine (covered_expanded_known C L h (fun x hx tok ht => ?_) _ one).of_mem inner
      rw [List.mem_singleton.mp hx] at ht
      exact cov w hw tok ht
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      cases shape : shapeTy (NameScope.of pr l3 p n f d) pt site w with
      | error r =>
        rw [shape] at hu
        have bad : (none : Option Ty) = some u := hu
        cases bad
      | ok v =>
        rw [shape] at hu
        have same : v = u := Option.some.inj hu
        subst same
        cases List.mem_singleton.mp inner
        exact covered_shape_known C L h (cov w hw) shape

/-- A written argument list of a retained declaration expands to known
types in the original program. -/
theorem expanded_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {pt : Point} {site : Site} {items : List TyW}
    (hw : ∀ t ∈ items, (pt, t, site) ∈ rawItems d) :
    ∀ xs, (expandArgs (NameScope.of pr l3 p n f d) pt site items).1 = some xs →
      XKnown (key p m) xs :=
  covered_expanded_known C L h fun t ht =>
    raw_covered C.source (decls_file (retained_decls h)).2 (hw t ht)

end Kernel.L3.ModuleInput
