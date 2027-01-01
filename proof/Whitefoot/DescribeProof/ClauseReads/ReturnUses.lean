module

import all Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.DescribeProof.ClauseReads.Entry
public import Whitefoot.StateProof.CallReads
public import Whitefoot.StateCallsAgree

/-!
# What the clauses of a call's return read (part L8)

A call's continuation adds the callee's postconditions and the type invariants
its results and written references carry (`CallInfo.returnClauses`). Each read of
such a clause begins at a parameter, at the result or at a named constant, and
one through a reference at a reference parameter (`return_rooted`): a route's
binders stand for fields of the result, and no result is a reference.

So the reads are available where each reference parameter that a clause reads
through is there (`PassedThere`): it is valid in the return's history, and the
store the read selects holds a value of its type at what it names
(`return_available`). Where every parameter is passed by value nothing is left
to show (`return_available_values`), as for a call that a row makes in place.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open StateProof ClauseRoots RelSubst ReadMapProof

variable {σ : StateSetting} {info : CallInfo σ}

/-! ## Where the clauses' reads begin -/

/-- A name a return's clause reads: the result, a parameter, or a named
constant. -/
def ReturnName (σ : StateSetting) (info : CallInfo σ) (x : String) : Prop :=
  x = info.contract.result ∨ (∃ ty, (x, ty) ∈ info.ctx.params) ∨ (σ.constant x).isSome = true

/-- A name a return's clause reads through: a reference parameter. -/
def ReturnReference (σ : StateSetting) (info : CallInfo σ) (x : String) : Prop :=
  ∃ ty, (x, ty) ∈ info.ctx.params ∧ (σ.referent ty).isSome = true

/-- What the clauses of a call are formed in: its callee takes no route's
binder from the context, and gives back no reference. -/
structure ReturnShape (info : CallInfo σ) : Prop where
  clauses : info.clausesFormed = true
  fields : info.ctx.routeFields = []
  result : σ.referent info.resultTy = none

private theorem post_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (result : σ.referent info.resultTy = none)
    {A D : String → Prop} {ctx : PlaceCtx σ.toRelSetting} {s : Stated} (names : ∀ y, ReturnName σ info y → A y)
    (references : ∀ y, ReturnReference σ info y → D y)
    (h : statedFailure σ.toRelSetting ctx .postcondition s = none) (params : ctx.params = info.ctx.params)
    (results : ∀ p ∈ ctx.results, p = (info.contract.result, info.resultTy))
    (fields : ∀ p ∈ ctx.routeFields, A p.1 ∧ σ.referent p.2 = none) : StatedRooted A D s := by
  refine rooted_of_formed laws (fun x ty hx => ?_) h
  have const : (∃ c, σ.constant x = some (ty, c)) → A x ∧ ((σ.referent ty).isSome = true → D x) := by
    rintro ⟨c, hc⟩
    refine ⟨names x (.inr (.inr (by rw [hc]; rfl))), fun href => ?_⟩
    rw [plain x ty c hc] at href
    cases href
  rcases rootTy_source hx with hx | hx
  · obtain ⟨kd, hk, hq⟩ := List.mem_flatMap.1 hx
    have hk' : kd = .parameter ∨ kd = .constant ∨ kd = .definition ∨ kd = .result ∨ kd = .routeField := by
      simpa [PlaceKind.row] using hk
    rcases hk' with rfl | rfl | rfl | rfl | rfl
    · have hq' : (x, ty) ∈ ctx.params := hq
      rw [params] at hq'
      exact ⟨names x (.inr (.inl ⟨ty, hq'⟩)), fun href => references x ⟨ty, hq', href⟩⟩
    · exact const (rootTy_source.constant_of_ofKind hq)
    · simp [PlaceCtx.ofKind] at hq
    · obtain ⟨hx, ht⟩ := Prod.mk.inj (results (x, ty) hq)
      refine ⟨names x (.inl hx), fun href => ?_⟩
      rw [ht, result] at href
      cases href
    · have here := fields (x, ty) hq
      refine ⟨here.1, fun href => ?_⟩
      rw [show σ.referent ty = none from here.2] at href
      cases href
  · exact const hx

private theorem routed_shape (ctx : PlaceCtx σ.toRelSetting) (rt : Route) :
    routedCtx σ.toRelSetting ctx rt = ctx ∨ ∃ x ty, routedCtx σ.toRelSetting ctx rt =
      { ctx with
        results := ctx.results.filter (·.1 != x),
        routeFields := rt.binds.filterMap fun b =>
          (σ.payloadField ty rt.variant b.field).map fun (_, fty) => (b.bound, fty) } := by
  unfold routedCtx
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, _, rfl⟩

/-- Each read of a postcondition as written begins at a binder of its route, at
the result, at a parameter or at a named constant, and each through a reference
at a reference parameter: no field of a value is a reference [REF-1]. -/
theorem postcondition_body_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {e : Ensures}
    (he : e ∈ info.contract.ensures) :
    StatedRooted (fun y => (∃ rt, e.route = some rt ∧ ∃ b ∈ rt.binds, b.bound = y) ∨ ReturnName σ info y)
      (ReturnReference σ info) e.body := by
  have formed := shape.clauses
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at formed
  have form := formed.1 e he
  have results : ∀ p ∈ info.returnCtx.results, p = (info.contract.result, info.resultTy) :=
    fun p hp => List.mem_singleton.1 hp
  have none_ : info.returnCtx.routeFields = [] := shape.fields
  obtain ⟨route, body⟩ := e
  cases route with
  | none =>
    have form : (statedFailure σ.toRelSetting info.returnCtx .postcondition body).isNone = true := form
    refine post_rooted laws plain shape.result (fun _ h => .inr h) (fun _ h => h) (Option.isNone_iff_eq_none.1 form)
      rfl results (fun p hp => ?_)
    rw [none_] at hp
    cases hp
  | some rt =>
    have form : ((routeFailure σ.toRelSetting info.returnCtx rt).isNone &&
        (statedFailure σ.toRelSetting (routedCtx σ.toRelSetting info.returnCtx rt) .postcondition body).isNone) = true :=
      form
    have form' := Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 form).2
    rcases routed_shape info.returnCtx rt with eq | ⟨x, ty, eq⟩
    · rw [eq] at form'
      refine post_rooted laws plain shape.result (fun _ h => .inr h) (fun _ h => h) form' rfl results
        (fun p hp => ?_)
      rw [none_] at hp
      cases hp
    · rw [eq] at form'
      refine post_rooted laws plain shape.result (fun _ h => .inr h) (fun _ h => h) form' rfl
        (fun p hp => results p (List.mem_filter.1 hp).1) (fun p hp => ?_)
      obtain ⟨b, hb, made⟩ := List.mem_filterMap.1 hp
      obtain ⟨⟨i, fty⟩, field, rfl⟩ := Option.map_eq_some_iff.1 made
      exact ⟨.inl ⟨rt, rfl, b, hb, rfl⟩, laws.part_plain ty fty (.inr (.inl ⟨_, _, _, field⟩))⟩

private theorem postcondition_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {e : Ensures}
    (he : e ∈ info.contract.ensures) :
    StatedRooted (ReturnName σ info) (ReturnReference σ info) (e.atResult info.contract.result).1 := by
  have rooted := postcondition_body_rooted laws plain shape he
  obtain ⟨route, body⟩ := e
  cases route with
  | none =>
    have away : ∀ y, ¬ ∃ rt, (none : Option Route) = some rt ∧ ∃ b ∈ rt.binds, b.bound = y := by
      rintro y ⟨_, eq, _⟩
      cases eq
    exact statedRooted_mono (fun y ha => ha.resolve_left (away y)) (fun _ hd => hd) body rooted
  | some rt =>
    show StatedRooted _ _ (body.substMany
      (rt.binds.map fun b => (b.bound, Term.payload (.name info.contract.result) rt.variant b.field)))
    refine rooted_subst (fun y => ?_) body rooted
    cases look : List.lookup y
        (rt.binds.map fun b => (b.bound, Term.payload (.name info.contract.result) rt.variant b.field)) with
    | some u =>
      rw [img_some look]
      obtain ⟨b, _, eq⟩ := List.mem_map.1 (RelSubst.mem_of_lookup look)
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ z hz => by cases hz⟩
    | none =>
      rw [img_none look]
      have other : ¬ ∃ rt', some rt = some rt' ∧ ∃ b ∈ rt'.binds, b.bound = y := by
        rintro ⟨_, same, b, hb, rfl⟩
        cases same
        exact RelSubst.not_mem_of_lookup_none look (List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩)
      refine ⟨fun ha => Or.inr (ha.resolve_left other), fun hd z hz => ?_⟩
      cases hz
      exact hd

private theorem rooted_single {A' D' : String → Prop} {b : String} {t : Term} {s : Stated} {refers : Prop}
    (h : StatedRooted (fun y => y = b ∨ (σ.constant y).isSome = true) (fun y => y = b ∧ refers) s)
    (constants : ∀ y, (σ.constant y).isSome = true → A' y) (begins : Rooted A' D' [] t)
    (through : refers → ∀ x, bareName t = some x → D' x) : StatedRooted A' D' (s.substMany [(b, t)]) := by
  refine rooted_subst (fun y => ?_) s h
  by_cases hy : y = b
  · subst hy
    rw [img_some (u := t) (by simp [List.lookup])]
    exact ⟨fun _ => begins, fun hd => through hd.2⟩
  · have differs : (y == b) = false := beq_eq_false_iff_ne.2 hy
    rw [img_none (by simp [List.lookup, differs])]
    exact ⟨fun ha => Or.inr (constants y (ha.resolve_left hy)), fun hd => absurd hd.1 hy⟩

private theorem given_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {s : Stated}
    (hs : s ∈ info.carriedPosts) : StatedRooted (ReturnName σ info) (ReturnReference σ info) s := by
  have formed := shape.clauses
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at formed
  unfold CallInfo.carriedPosts at hs
  obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
  have hk' : k = .postcondition := beq_iff_eq.1 hk
  subst hk'
  have form : (PlaceKind.postcondition != PlaceKind.postcondition ||
      (if x == info.contract.result then some info.resultTy
        else (info.returnCtx.params.lookup x).bind σ.referent).any
        fun bt => carriedFormed σ info.returnCtx bt c) = true := formed.2 (x, c, .postcondition) hm
  rw [show (PlaceKind.postcondition != PlaceKind.postcondition) = false from rfl, Bool.false_or] at form
  dsimp only
  by_cases same : (x == info.contract.result) = true
  · rw [ite_eq_left same] at form ⊢
    have form : carriedFormed σ info.returnCtx info.resultTy c = true := form
    refine rooted_single (carried_rooted laws plain (binder := (σ.carriedClause c).1) (ctx := info.returnCtx)
      (Option.isNone_iff_eq_none.1 form)) (fun y hy => .inr (.inr hy)) (Or.inr (Or.inl (beq_iff_eq.1 same)))
      fun refers => ?_
    rw [shape.result] at refers
    cases refers
  · rw [ite_eq_right same] at form ⊢
    cases look : info.returnCtx.params.lookup x with
    | none =>
      rw [look] at form
      cases form
    | some rty =>
      cases refers : σ.referent rty with
      | none =>
        rw [look, Option.bind_some, refers] at form
        cases form
      | some bt =>
        rw [look, Option.bind_some, refers] at form
        have form : carriedFormed σ info.returnCtx bt c = true := form
        have mem : (x, rty) ∈ info.ctx.params := RelSubst.mem_of_lookup look
        refine rooted_single (carried_rooted laws plain (binder := (σ.carriedClause c).1) (ctx := info.returnCtx)
          (Option.isNone_iff_eq_none.1 form)) (fun y hy => .inr (.inr hy))
          ⟨fun z hz => ?_, Or.inr (Or.inr (Or.inl ⟨rty, mem⟩))⟩ (fun _ z hz => by cases hz)
        cases hz
        exact ⟨by simp, rty, mem, by rw [refers]; rfl⟩

/-- Each read of a clause a return adds begins at the result, a parameter or a
named constant, and each through a reference at a reference parameter. -/
theorem return_rooted (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {s : Stated}
    {tag : Option String} (hs : (s, tag) ∈ info.returnClauses) :
    StatedRooted (ReturnName σ info) (ReturnReference σ info) s := by
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 hs
    have rooted := postcondition_rooted laws plain shape he
    rw [eq] at rooted
    exact rooted
  · obtain ⟨s', hs', eq⟩ := List.mem_map.1 hs
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    exact given_rooted laws plain shape hs'

/-- A clause of a type invariant that a return adds reads through the reference
parameter it is carried at, and through no other name. -/
private theorem carried_through (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {x : String} {c : σ.Carried}
    (hm : (x, c, PlaceKind.postcondition) ∈ invariantPositions σ.toRelSetting info.ctx) :
    StatedRooted (fun _ => True) (fun y => y = x ∧ (x == info.contract.result) = false)
      ((σ.carriedClause c).2.substMany
        [((σ.carriedClause c).1, if x == info.contract.result then Term.name x else .deref (.name x))]) := by
  have formed := shape.clauses
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at formed
  have form : (PlaceKind.postcondition != PlaceKind.postcondition ||
      (if x == info.contract.result then some info.resultTy
        else (info.returnCtx.params.lookup x).bind σ.referent).any
        fun bt => carriedFormed σ info.returnCtx bt c) = true := formed.2 (x, c, .postcondition) hm
  rw [show (PlaceKind.postcondition != PlaceKind.postcondition) = false from rfl, Bool.false_or] at form
  by_cases same : (x == info.contract.result) = true
  · rw [ite_eq_left same] at form ⊢
    have form : carriedFormed σ info.returnCtx info.resultTy c = true := form
    refine rooted_single (carried_rooted laws plain (binder := (σ.carriedClause c).1) (ctx := info.returnCtx)
      (Option.isNone_iff_eq_none.1 form)) (fun _ _ => True.intro) (Or.inr True.intro) fun refers => ?_
    rw [shape.result] at refers
    cases refers
  · rw [ite_eq_right same] at form ⊢
    cases look : (info.returnCtx.params.lookup x).bind σ.referent with
    | none =>
      rw [look] at form
      cases form
    | some bt =>
      rw [look] at form
      have form : carriedFormed σ info.returnCtx bt c = true := form
      refine rooted_single (carried_rooted laws plain (binder := (σ.carriedClause c).1) (ctx := info.returnCtx)
        (Option.isNone_iff_eq_none.1 form)) (fun _ _ => True.intro) ⟨fun z hz => ?_, Or.inr True.intro⟩
        (fun _ z hz => by cases hz)
      cases hz
      exact ⟨by simp, rfl, Bool.eq_false_iff.2 same⟩

/-- **A read a return's clause makes through a reference parameter is one of
the callee's contract reads there**, as EFF-5 reads the contract from the
states' view (`clauseReads`). -/
theorem return_reads (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info) {s : Stated}
    {tag : Option String} (hs : (s, tag) ∈ info.returnClauses) {u : ReadUse} (hu : u ∈ s.readUses)
    (selects : u.selection.isSome = true) :
    u ∈ clauseReads σ info.ctx u.root .postcondition
      (info.contract.ensures.map fun e => (e.atResult info.contract.result).1) := by
  refine List.mem_filter.2 ⟨?_, by simp [selects]⟩
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 hs
    refine List.mem_flatMap.2 ⟨s, List.mem_append_left _ (List.mem_map.2 ⟨e, he, ?_⟩), hu⟩
    rw [eq]
  · obtain ⟨s', hs', eq⟩ := List.mem_map.1 hs
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    unfold CallInfo.carriedPosts at hs'
    obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    obtain rfl : k = .postcondition := beq_iff_eq.1 hk
    dsimp only at hu
    obtain ⟨root, other⟩ := (stated_uses (carried_through laws plain shape hm) u hu).2 selects
    rw [other] at hu
    refine List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨(x, c, .postcondition), hm, ?_⟩), hu⟩
    unfold carriedAt
    simp [root]

/-- A read chapter 9's boundary has of a contract through a parameter is one of
its contract reads. -/
theorem contract_named {T K : Type} [TypeSys T] [ContractReads K] {b : Boundary T K} {x : String} {path : Bool × List String}
    (mem : path ∈ b.contractPaths x) :
    ∃ rd ∈ b.contractReads, rd.read.param = x ∧ rd.read.isCapturedLength b.params = path.1 := by
  obtain ⟨rd, hrd, kept⟩ := List.mem_filterMap.mp mem
  split at kept
  · rename_i is
    cases kept
    exact ⟨rd, hrd, beq_iff_eq.mp is, rfl⟩
  · cases kept

/-- Such a read is one of the contract reads of chapter 9's boundary through the
parameter, where the two views of the call agree. -/
theorem return_read_named (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {T K : Type} [TypeSys T] [ContractReads K] {name : String} {sig : EntrySig σ} {tyOf : T → σ.Ty} {b : Boundary T K}
    (agree : CallViewsAgree name sig tyOf b) (contract : info.contract = sig.contract) (ctx : info.ctx = sig.ctx)
    {s : Stated} {tag : Option String} (hs : (s, tag) ∈ info.returnClauses) {u : ReadUse} (hu : u ∈ s.readUses)
    (selects : u.selection.isSome = true) {p : BoundaryParam T} (hp : p ∈ b.params) (mode : p.mode ≠ .owned)
    (named : p.name = u.root) :
    ∃ rd ∈ b.contractReads, rd.read.param = u.root ∧
      rd.read.isCapturedLength b.params = (u.term.directLength?.isSome && sig.captures u.root) := by
  have read := return_reads laws plain shape hs hu selects
  rw [contract, ctx] at read
  have path : (u.term.directLength?.isSome && sig.captures u.root,
      ReadUse.tokens σ (formalReads σ sig u.root) false u) ∈ sig.contractPaths u.root := by
    unfold EntrySig.contractPaths
    exact List.mem_append_right _ (List.mem_map.2 ⟨u, read, rfl⟩)
  have path := agree.contract p hp mode _ (by rw [named]; exact path)
  rw [named] at path
  exact contract_named path

/-- Agreement on a captured occurrence supplies the range mode needed
by the entry capture. Looking only at a reference parameter's mode
would also admit Entries. -/
theorem return_count_mode (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {T K : Type} [TypeSys T] [ContractReads K] {name : String} {sig : EntrySig σ} {tyOf : T → σ.Ty} {b : Boundary T K}
    (agree : CallViewsAgree name sig tyOf b) (contract : info.contract = sig.contract) (ctx : info.ctx = sig.ctx)
    (params : info.sig.params = sig.params)
    {s : Stated} {tag : Option String} (hs : (s, tag) ∈ info.returnClauses) {u : ReadUse} (hu : u ∈ s.readUses)
    (count : info.capturedCount u = true) :
    ∃ p ∈ b.params, p.name = u.root ∧ p.mode = .rangeRef := by
  obtain ⟨direct, kind⟩ := Bool.and_eq_true_iff.mp count
  obtain ⟨early, sel, _⟩ := (located_uses (return_rooted laws plain shape hs) u hu).direct direct
  have captured : sig.captures u.root = true := by
    unfold EntrySig.captures at kind ⊢
    rw [params] at kind
    exact kind
  obtain ⟨⟨x, ty, ref⟩, mem, yes⟩ := List.any_eq_true.mp captured
  change ((x == u.root && ref) && (σ.referent ty).any σ.capturesLength) = true at yes
  obtain ⟨eq, isRef⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  have root := beq_iff_eq.mp eq
  have listed : u.root ∈ b.params.map (·.name) := by
    rw [← agree.params]
    exact List.mem_map.mpr ⟨_, mem, root⟩
  obtain ⟨p, hp, pname⟩ := List.mem_map.mp listed
  have mode : p.mode ≠ .owned :=
    bne_iff_ne.mp ((agree.modes _ mem p hp (root.trans pname.symm)).symm.trans isRef)
  obtain ⟨rd, _, named, classified⟩ :=
    return_read_named laws plain shape agree contract ctx hs hu (by rw [sel]; rfl) hp mode pname
  rw [direct, captured] at classified
  obtain ⟨q, hq, found⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp classified).2
  obtain ⟨same, cap⟩ := Bool.and_eq_true_iff.mp found
  exact ⟨q, hq, (beq_iff_eq.mp same).trans named, beq_iff_eq.mp (Bool.and_eq_true_iff.mp cap).1⟩

/-! ## What a call was given -/

/-- Two frames of one return hold one reference at a parameter of a reference
type. -/
theorem parameter_same {st : State σ} {v : SValuation} {params params' : List (RootEntry σ.toRelSetting)}
    (args : ReturnArgs σ st info v params) (args' : ReturnArgs σ st info v params') {e : RootEntry σ.toRelSetting}
    (he : e ∈ params) (refers : ∀ w, e.held ≠ .owned w) (refers' : ∀ e' ∈ params', (e'.name, e'.ty) = (e.name, e.ty) →
      ∀ w, e'.held ≠ .owned w) : ∃ e' ∈ params', e'.name = e.name ∧ e'.held = e.held := by
  have mem : (e.name, e.ty) ∈ params'.map fun e => (e.name, e.ty) := by
    rw [args'.1, ← args.1]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨e', he', eq⟩ := List.mem_map.1 mem
  obtain ⟨name, ty⟩ := Prod.mk.inj eq
  refine ⟨e', he', name, ?_⟩
  rcases (args.2.2 e he).2 with ⟨_, w, _, held, _⟩ | ⟨r, _, look, content, _⟩
  · exact absurd held (refers w)
  rcases (args'.2.2 e' he').2 with ⟨_, w, _, held, _⟩ | ⟨r', _, look', content', _⟩
  · exact absurd held (refers' e' he' eq w)
  rw [name] at look'
  obtain rfl := Option.some.inj (look.symm.trans look')
  exact Option.some.inj (content'.symm.trans content)

/-- A parameter of a return's frame holds a reference where its type is one,
and a value elsewhere. -/
theorem parameter_held {st st' : State σ} (formed : info.formedIn st = true) {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} (args : ReturnArgs σ st' info v params) {e : RootEntry σ.toRelSetting}
    (he : e ∈ params) :
    (σ.referent e.ty = none → ∃ w, e.held = .owned w) ∧
      ((σ.referent e.ty).isSome = true → ∀ w, e.held ≠ .owned w) := by
  obtain ⟨names, _, each⟩ := args
  rcases (each e he).2 with ⟨x, w, given, held, _⟩ | ⟨r, rty, _, _, _, refers, held⟩
  · refine ⟨fun _ => ⟨w, held⟩, fun refers => ?_⟩
    have parts := CallReads.formed_of formed
    have mem : (e.name, e.ty) ∈ info.ctx.params := by
      rw [← names]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    obtain ⟨y, passed, _⟩ := parts.args _ _ mem
    rw [ite_eq_left refers] at passed
    exact absurd (List.mem_map.2 ⟨_, RelSubst.mem_of_lookup passed, rfl⟩)
      (CallReads.nodup_apart parts.keys e.name (List.mem_map.2 ⟨_, RelSubst.mem_of_lookup given, rfl⟩))
  · refine ⟨fun none_ => ?_, fun _ w eq => ?_⟩
    · rw [refers] at none_
      cases none_
    · rcases held with ⟨p, ks, held⟩ | ⟨b, es, ks, held⟩
      · rw [held] at eq
        cases eq
      · rw [held] at eq
        cases eq

/-- The counts of a return do not depend on the history its clauses are read in. -/
theorem _root_.Kernel.ReturnCounts.viewed {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {before after : Store} {h h' : σ.History}
    (counts : ReturnCounts σ info (returnFrame σ params result before after h)) :
    ReturnCounts σ info (returnFrame σ params result before after h') := by
  intro s tag hs u hu count
  obtain ⟨param, early, e, ty, b, es, ks, rest⟩ := counts s tag hs u hu count
  exact ⟨param, early, e, ty, b, es, ks, rest⟩

/-- The retained argument is identified in the actual return frame.
The capture and the selection are both justified at entry. Neither
obligation asks for a place in the replacement store. -/
theorem return_count_source (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {st st' : State σ} (formed : info.formedIn st = true) {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {before after : Store}
    {history : σ.History} (args : ReturnArgs σ st' info v params) (named : result.name = info.contract.result)
    {s : Stated} {tag : Option String} (hs : (s, tag) ∈ info.returnClauses) {u : ReadUse} (hu : u ∈ s.readUses)
    (count : info.capturedCount u = true)
    (capture : ∀ e ∈ params, e.name = u.root → ∀ ty, σ.referent e.ty = some ty →
      σ.capturesLength ty = true →
      (∃ p mode, captureTyped σ ty (some mode) before p e.held = true) ∧
      (∀ b es ks, e.held = .range b es ks →
        inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) ∧
      ∀ r, info.refs.lookup e.name = some r → st'.readsTarget r = true → SelectedSource σ st' v before r e.held ty) :
    let f := returnFrame σ params result before after history
    ReturnReadSource σ st' info v f u ∧ u.root ∈ info.contract.params ∧ u.CountAvailable σ f := by
  obtain ⟨direct, kind⟩ := Bool.and_eq_true_iff.mp count
  have loc := located_uses (return_rooted laws plain shape hs) u hu
  obtain ⟨early, sel, length⟩ := loc.direct direct
  unfold EntrySig.captures CallInfo.sig at kind
  obtain ⟨q, mem, yes⟩ := List.any_eq_true.mp kind
  obtain ⟨⟨x, t⟩, hx, rfl⟩ := List.mem_map.mp mem
  change ((x == u.root && (σ.referent t).isSome) && (σ.referent t).any σ.capturesLength) = true at yes
  obtain ⟨atRoot, cap⟩ := Bool.and_eq_true_iff.mp yes
  have root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp atRoot).1
  obtain ⟨ty, ref, ordinary⟩ := (Option.any_eq_true _ _).mp cap
  have param : u.root ∈ info.contract.params := by
    rw [← (CallReads.formed_of formed).params]
    exact List.mem_map.mpr ⟨_, hx, root⟩
  rw [← args.1] at hx
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
  obtain ⟨name, tp⟩ := Prod.mk.inj eq
  have same := name.trans root
  rw [← tp] at ref
  obtain ⟨⟨p, mode, typed⟩, counted, picked⟩ := capture e he same ty ref ordinary
  have whole : ((result :: params).map (·.name)).Nodup := by
    rw [List.map_cons, named]
    exact args.2.1
  have found : (returnFrame σ params result before after history).lookup u.root = some e := by
    rw [← same]
    exact CallReads.lookup_named whole (List.mem_cons_of_mem _ he)
  have available := ReadUse.countAvailable_of_capture sel length found ref ordinary typed counted
  refine ⟨Or.inr ⟨param, rfl, loc.2.1, available, ?_⟩, param, available⟩
  rw [same] at picked
  exact fun r hr used => ⟨e, ty, found, ref, picked r hr used⟩

/-! ## The reads of a return's clauses -/

/-- What a reference parameter of a return's frame names is there, for a read
that selects its referent at the entry, or at the end: the reference is valid
in the return's history, and in the store the read selects its place holds a
value of the referent type, or each element it names one of the element type,
of which there are no more than a length counts. -/
def PassedThere (σ : StateSetting) (before after : Store) (history : σ.History) (atEntry : Bool)
    (e : RootEntry σ.toRelSetting) : Prop :=
  σ.refValid history e.root = true ∧ ∃ rty, σ.referent e.ty = some rty ∧
    ((∃ p ks w, e.held = .ref p ks ∧ ownedAt (if atEntry then before else after) p = some w ∧
        σ.typed w rty = true) ∨
      ∃ b es ks, e.held = .range b es ks ∧ es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
        ElementsHeld σ (if atEntry then before else after) rty es ∧
        inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true)

/-- What the clauses of a return read is available in its frame, where what
each reference they read through names is there. -/
theorem return_available (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {before after : Store}
    {history : σ.History} (names : params.map (fun e => (e.name, e.ty)) = info.ctx.params)
    (nodup : (info.contract.result :: params.map (·.name)).Nodup) (named : result.name = info.contract.result)
    (value : ∃ w, result.held = .owned w)
    (stand : ∀ x, (σ.constant x).isSome = true → (after.get? ⟨.constant x, []⟩).isSome = true)
    (values : ∀ e ∈ params, σ.referent e.ty = none → ∃ w, e.held = .owned w)
    (there : ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses, ∀ atEntry, u.selection = some atEntry →
      info.capturedCount u = false → ∀ e ∈ params, e.name = u.root → (σ.referent e.ty).isSome = true →
        PassedThere σ before after history atEntry e) :
    ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      info.capturedCount u = false →
      u.available σ (returnFrame σ params result before after history) := by
  intro s tag hs u hu physical
  obtain ⟨begins, through⟩ := stated_uses (return_rooted laws plain shape hs) u hu
  have whole : ((result :: params).map (·.name)).Nodup := by
    rw [List.map_cons, named]
    exact nodup
  have found : ∀ e ∈ result :: params,
      (returnFrame σ params result before after history).lookup e.name = some e :=
    fun e he => CallReads.lookup_named whole he
  have param : ∀ x ty, (x, ty) ∈ info.ctx.params → ∃ e ∈ params, e.name = x ∧ e.ty = ty := by
    intro x ty h
    rw [← names] at h
    obtain ⟨e, he, eq⟩ := List.mem_map.1 h
    exact ⟨e, he, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩
  cases sel : u.selection with
  | none =>
    unfold ReadUse.available
    rw [sel]
    refine ⟨holds_root rfl ?_, fun e he none_ => ?_⟩
    · rcases begins with h | ⟨ty, h⟩ | h
      · refine .inl ⟨result, ?_⟩
        rw [h, ← named]
        exact found result List.mem_cons_self
      · obtain ⟨e, he, eq, _⟩ := param _ _ h
        refine .inl ⟨e, ?_⟩
        rw [← eq]
        exact found e (List.mem_cons_of_mem _ he)
      · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 h
        exact .inr ⟨ty, k, hk, stand _ h⟩
    · have he' : (result :: params).find? (·.name == u.root) = some e := he
      rcases List.mem_cons.1 (List.mem_of_find?_eq_some he') with rfl | hm
      · exact value
      · exact values e hm none_
  | some atEntry =>
    obtain ⟨ty, hp, refers⟩ := through (by rw [sel]; rfl)
    obtain ⟨e, he, eq, rfl⟩ := param _ _ hp
    obtain ⟨valid, rty, hr, held⟩ := there s tag hs u hu atEntry sel physical e he eq refers
    have look := found e (List.mem_cons_of_mem _ he)
    rw [eq] at look
    rcases held with ⟨p, ks, w, held, content, typed⟩ | ⟨b, es, ks, held, distinct, covered, elements, counted⟩
    · exact available_place laws sel look valid hr held content typed
    · exact available_range laws sel look valid hr held distinct covered elements counted

/-- Where every parameter of the return holds a value, no clause reads through
a reference. -/
theorem return_available_values (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    {st st' : State σ} (formed : info.formedIn st = true) {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {before after : Store}
    {history : σ.History} (args : ReturnArgs σ st' info v params) (given : ResultEntry σ info result)
    (stand : ∀ x, (σ.constant x).isSome = true → (after.get? ⟨.constant x, []⟩).isSome = true)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) :
    ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      info.capturedCount u = false →
      u.available σ (returnFrame σ params result before after history) := by
  obtain ⟨named, _, w, held, _⟩ := given
  refine return_available laws plain shape args.1 args.2.1 named ⟨w, held⟩ stand (fun e he _ => owned e he) ?_
  intro _ _ _ _ _ _ _ _ e he _ refers
  obtain ⟨x, value⟩ := owned e he
  exact absurd value ((parameter_held formed args he).2 refers x)

end ClauseReads
end Kernel
