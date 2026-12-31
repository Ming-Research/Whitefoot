module

public import Whitefoot.TypeProof.InputInventory
public import Whitefoot.TypeProof.ScopeTypes

/-! # Typing a declaration from a module's restricted input (#1560)

A declaration is typed twice: in the scope and inventory of its module's
restricted input, and in the original program's. Where the two scopes agree
on the uses the declaration writes and the two inventories agree at the
types the original typing forms, both typings give the same state, and the
restricted context is the original one with its scope and inventory
replaced. `Reads` collects what the two scopes must agree on; every type the
original typing forms has nominals in `key`. -/

@[expose] public section


namespace Kernel.L3.InputTyping

open TypingState (Returns returnsBind returnsPure returnsAfter returnsYield returnsLoop Next)
open Modules (PlaceW AtomW ExprW CallW StmtW TyW Site Param indexed)
open ModuleTables (Known known_named known_run known_param)
open InputInventory (Agree known_unit known_u64 element_known fieldOf_eq fieldMode_eq fieldOf_known isWindow_eq
  measuresOf_eq judgeMsr1Borrow_eq)
open _root_.Kernel.L3.Scope (WhenSome)

variable {α β γ : Type} {key : DeclId → Prop}

/-! ## Two runs of typing -/

theorem bind_congr' {m : TM α} {k l : α → TM β} {Q : α → Prop} (hm : Returns m Q)
    (h : ∀ a, Q a → k a = l a) : m >>= k = m >>= l := by
  funext s
  exact congrFun (h _ (hm.run s)) (m.run s).2

/-- Two loops agree where their bodies agree at every accumulator the
second loop reaches. -/
theorem loop_congr {xs : List γ} {init : β} {f g : γ → β → TM (ForInStep β)} {P : β → Prop}
    (h0 : P init) (step : ∀ x ∈ xs, ∀ y, P y → f x y = g x y ∧ Returns (g x y) (Next P)) :
    forIn xs init f = forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, (step x List.mem_cons_self init h0).1]
    refine bind_congr' (step x List.mem_cons_self init h0).2 fun r hr => ?_
    cases r with
    | done => exact hr.elim
    | yield y => exact ih hr fun a ha => step a (List.mem_cons_of_mem _ ha)

/-- The restricted typing's context: the original one with the restricted
scope and inventory. -/
def lift (a : NameScope) (ia : Inventory) (cx : TCtx) : TCtx := { cx with sc := a, inv := ia }

variable {a : NameScope} {ia : Inventory} {cx : TCtx} {pt : Point}

theorem lift_sc : (lift a ia cx).sc = a := rfl
theorem lift_inv : (lift a ia cx).inv = ia := rfl
theorem lift_bounds : (lift a ia cx).bounds = cx.bounds := rfl
theorem lift_locals : (lift a ia cx).locals = cx.locals := rfl
theorem lift_localTy (l : LocalDecl) : (lift a ia cx).localTy l = cx.localTy l := rfl

/-! ## Known modes and locals -/

def KnownMT (key : DeclId → Prop) : MT → Prop
  | .owned t | .ref (.one t) | .ref (.run _ t) => Known key t
  | .unread _ => True

theorem fieldMode_known {inv : Inventory} {t ft : Ty} {name : String} {v : Option String}
    (h : Known key ft) : KnownMT key (fieldMode inv t name v ft) := by
  unfold fieldMode
  split
  · exact h
  · trivial

theorem constMode_known {o : Option Ty} (h : ∀ t, o = some t → Known key t) :
    KnownMT key (constMode o) := by
  cases o with
  | none => trivial
  | some t => exact ModuleTables.known_subst (σ := []) (fun _ h => nomatch h) _ (h t rfl)

abbrev Locals := List ((String × Point × ScopeKey) × LocalTy)

def KnownLocals (key : DeclId → Prop) (ls : Locals) : Prop := ∀ x ∈ ls, KnownMT key x.2.mt

theorem KnownLocals.lookup {ls : Locals} (h : KnownLocals key ls) {k : String × Point × ScopeKey}
    {v : LocalTy} (get : ls.lookup k = some v) : KnownMT key v.mt := by
  induction ls with
  | nil => cases get
  | cons x xs ih =>
    obtain ⟨k', lt⟩ := x
    rw [List.lookup] at get
    split at get
    · cases get
      exact h _ List.mem_cons_self
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) get

theorem KnownLocals.append {ls more : Locals} (l : KnownLocals key ls) (r : KnownLocals key more) :
    KnownLocals key (ls ++ more) := fun x hx => (List.mem_append.mp hx).elim (l x) (r x)

theorem KnownLocals.one {k : String × Point × ScopeKey} {v : LocalTy} (h : KnownMT key v.mt) :
    KnownLocals key [(k, v)] := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact h

theorem KnownLocals.nil : KnownLocals key [] := fun _ h => nomatch h

theorem paramKnown {sc : NameScope} {x : Param} (h : Known key (elabTy! sc none x.ty)) :
    KnownMT key (paramMT sc x) := by
  unfold paramMT
  cases read : declaredTy sc x.ty with
  | none => trivial
  | some u =>
    rw [declaredTy_some read] at h
    dsimp only
    split
    · cases u <;> first | exact h | exact known_run.mp h
    · exact h

theorem KnownMT.subst {m : MT} {σ : List Ty} {ρ : List CArg} {φ : List FnTy} (h : KnownMT key m)
    (args : ∀ u ∈ σ, Known key u) : KnownMT key (m.subst σ ρ φ) := by
  cases m with
  | owned t => exact ModuleTables.known_subst args _ h
  | ref k => cases k <;> exact ModuleTables.known_subst args _ h
  | unread _ => trivial

/-! ## The reads of a declaration's scope -/

/-- A source callee's signature, read in its scope in each program. -/
structure SigReads (key : DeclId → Prop) (sa sb : NameScope) (d : Modules.DeclView) : Prop where
  params : expandParams sa d.header.generics = expandParams sb d.header.generics
  sig : ∀ x ∈ d.header.params ++ d.header.results, paramMT sa x = paramMT sb x
  known : ∀ x ∈ d.header.results, KnownMT key (paramMT sb x)

/-- An interface's member signatures, read in its scope in each program. -/
structure MemberReads (key : DeclId → Prop) (a b : NameScope) (r : Modules.DeclRef)
    (iface : Modules.DeclView) : Prop where
  miss : scopeOf b r iface = none → scopeOf a r iface = none
  hit : ∀ isb, scopeOf b r iface = some isb → ∃ isa, scopeOf a r iface = some isa ∧
    ∀ mem ∈ iface.members, ∀ x ∈ mem.sig.params ++ mem.sig.results, paramMT isa x = paramMT isb x
  known : ∀ isb, scopeOf b r iface = some isb → ∀ mem ∈ iface.members, ∀ x ∈ mem.sig.results,
    KnownMT key (paramMT isb x)

/-- What a resolved callee reads of the two scopes. -/
def CalleeOK (key : DeclId → Prop) (a b : NameScope) : Option CalleeIs → Prop
  | some (.construct id _) => key id ∧ L3.constructionHeader a id = L3.constructionHeader b id
  | some (.member r iface _) => MemberReads key a b r iface
  | some (.source m f d) =>
    SigReads key (NameScope.of b.pr b.l3 a.p m f d) (NameScope.of b.pr b.l3 b.p m f d) d
  | some (.formal g) => g ∈ b.d.header.generics
  | _ => True

/-- The lexical use of a callee's lookup. -/
abbrev calleeUse (c : CallW) (pt : Point) : NameUse :=
  { path := c.callee, domain := .lexical, admits := [.function, .fnParam],
    role := "callee name", rule := "OP-7", point := pt, site := c.site }

/-- Whether a callee is resolved as a type's. -/
abbrev typeNamed (c : CallW) : Bool :=
  c.member.isSome || isTypeSpelling ((c.callee.comps.getLast?).getD "")

/-- What one call written at `pt` reads of the two scopes. -/
structure CallReads (key : DeclId → Prop) (a b : NameScope) (pt : Point) (c : CallW) : Prop where
  typeUse : typeNamed c = true → lookup a (typeCalleeUse c.callee pt c.member c.site) =
    lookup b (typeCalleeUse c.callee pt c.member c.site)
  fnUse : typeNamed c = false → lookup a (calleeUse c pt) = lookup b (calleeUse c pt)
  source : typeNamed c = false → ∀ r dv cls, lookup b (calleeUse c pt) = .ok (.target (.decl r dv) cls) →
    declSource a.p r dv = declSource b.p r dv
  typed : typeNamed c = true → ∀ x, typeCallee b pt c.callee c.member c.site = .ok x → CalleeOK key a b x
  callee : typeNamed c = false → ∀ r dv cls m f, lookup b (calleeUse c pt) = .ok (.target (.decl r dv) cls) →
    declSource b.p r dv = some (m, f) → CalleeOK key a b (some (.source m f dv))
  targs : expandArgs a pt c.site c.targs = expandArgs b pt c.site c.targs
  targsKinds : argumentKinds a pt c.site c.targs = argumentKinds b pt c.site c.targs
  bareKinds : argumentKinds a pt c.site c.bare = argumentKinds b pt c.site c.bare
  bare : expandArgs a pt c.site c.bare = expandArgs b pt c.site c.bare
  targsJudged : judgedArgs a pt c.site c.targs = judgedArgs b pt c.site c.targs
  targsJudgedKnown : ∀ xs, judgedArgs b pt c.site c.targs = some xs → ∀ t ∈ XArg.types xs, Known key t
  targsKnown : ∀ xs, (expandArgs b pt c.site c.targs).1 = some xs → ∀ t ∈ XArg.types xs, Known key t
  targsRead : L3.FullArguments.read a pt c.site c.targs = L3.FullArguments.read b pt c.site c.targs
  bareRead : L3.FullArguments.read a pt c.site c.bare = L3.FullArguments.read b pt c.site c.bare
  bareKnown : ∀ xs, (expandArgs b pt c.site c.bare).1 = some xs → ∀ t ∈ XArg.types xs, Known key t

/-- The use of a destructuring's type name. -/
abbrev destrUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .constructor, admits := [.structCtor], role := "destructuring type name",
    point := pt, site }

structure DestrReads (key : DeclId → Prop) (a b : NameScope) (pt : Point) (q : Modules.Path)
    (site : Site) : Prop where
  use : lookup a (destrUse q pt site) = lookup b (destrUse q pt site)
  found : ∀ r dv cls, lookup b (destrUse q pt site) = .ok (.target (.decl r dv) cls) →
    key (DeclId.ofRef b.p.stdRoot r)

/-- What typing reads of its scope, compared between the restricted scope
`a` and the original scope `b` of one declaration, with the inventory reads
at known types. A lookup field concerns a use the declaration writes, and a
known field a type the original reads give. -/
structure Reads (key : DeclId → Prop) (a b : NameScope) (ia ib : Inventory) : Prop where
  pr : a.pr = b.pr
  l3 : a.l3 = b.l3
  m : a.m = b.m
  d : a.d = b.d
  std : a.p.stdRoot = b.p.stdRoot
  inv : Agree key ia ib
  single : ∀ u : NameUse, u.path.single?.isSome = true → lookup a u = lookup b u
  params : expandParams a b.d.header.generics = expandParams b b.d.header.generics
  constParamKnown : ∀ name, Known key ((constParamTy b name).getD Ty.u64)
  namedConst : ∀ u : NameUse, u.path.single?.isSome = true → ∀ mm nn dv,
    lookup b u = .ok (.target (.decl (.decl mm nn) dv) .namedConst) →
    namedConstTy a mm nn = namedConstTy b mm nn ∧ ∀ t, namedConstTy b mm nn = some t → Known key t
  written : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → elabTy a pt s w = elabTy b pt s w
  writtenKnown : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → ∀ t, elabTy b pt s w = .ok t → Known key t
  shapes : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → shapeTy a pt s w = shapeTy b pt s w
  suffixes : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → ∀ j,
    shapeArgs a pt s false 1 (w.drop j) = shapeArgs b pt s false 1 (w.drop j)
  shapesKnown : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → ∀ t, shapeTy b pt s w = .ok t → Known key t
  header : ∀ x ∈ b.d.header.params, paramMT a x = paramMT b x
  headerKnown : ∀ x ∈ b.d.header.params, KnownMT key (paramMT b x)
  intros : ∀ r, introductions a r = introductions b r
  formals : ∀ g ∈ b.d.header.generics, ∀ s, g.fnSig = some s →
    ∀ x ∈ s.params ++ s.results, paramMT a x = paramMT b x
  formalsKnown : ∀ g ∈ b.d.header.generics, ∀ s, g.fnSig = some s →
    ∀ x ∈ s.results, KnownMT key (paramMT b x)
  preludeKnown : ∀ n f, Prelude.function? n = some f →
    ∀ x ∈ f.header.results, KnownMT key (paramMT (preludeScope n f.header) x)
  ops : ∀ ctx op ts us, (∀ u ∈ us, Known key u) → opRowType ia ctx op ts us = opRowType ib ctx op ts us
  opsKnown : ∀ ctx op ts us t, opRowType ib ctx op ts us = some t → (∀ u ∈ ts ++ us, Known key u) →
    Known key t
  calls : ∀ j c, (j, c) ∈ b.d.writtenCalls → CallReads key a b (some j) c
  destrs : ∀ i s, (i, s) ∈ indexed b.d.stmts → ∀ q bare bs rest src moved,
    s.kind = .letDestr q bare bs rest src moved → DestrReads key a b (some i) q s.site

section
variable {b : NameScope} {ib : Inventory}

theorem Reads.singleMk (R : Reads key a b ia ib) (x : String) (dom : NameDomain)
    (ad : List DeclClass) (role rule : String) (cond : Nat) (pt : Point) (site : Site) :
    lookup a ⟨⟨.here, [x]⟩, dom, ad, role, rule, cond, pt, site⟩ =
      lookup b ⟨⟨.here, [x]⟩, dom, ad, role, rule, cond, pt, site⟩ :=
  R.single _ rfl

theorem Reads.constParam (R : Reads key a b ia ib) (name : String) :
    constParamTy a name = constParamTy b name := by
  simp only [constParamTy, R.d, R.params]

theorem Reads.bounds (R : Reads key a b ia ib) : boundsOf a a.d = boundsOf b b.d := by
  simp only [boundsOf, R.d, R.params]

theorem Reads.headerLocals (R : Reads key a b ia ib) : headerTy a = headerTy b := by
  unfold Kernel.headerTy
  rw [R.d]
  exact List.map_congr_left fun x hx => by simp only [R.header x hx]

end

theorem noteEq {a b : NameScope} (h : a.p.stdRoot = b.p.stdRoot) (owner : DeclId)
    (k : Modules.DeclRef → Modules.UseKind) (site : Site) :
    note a owner k site = note b owner k site := by
  simp only [note, h]

/-! ## Places -/

def placeOK (key : DeclId → Prop) (acc : PlaceTy × Bool × Nat) : Prop := KnownMT key acc.1.mt

/-- One step of a place's walk keeps its accumulator known. -/
syntax "place_step_known " term:max term:max : tactic
macro_rules
  | `(tactic| place_step_known $A $valid) => `(tactic| (
    dsimp only
    split
    · split
      all_goals repeat' first
        | with_reducible refine returnsYield ?_
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | exact $valid
        | exact known_u64
        | exact known_run.mpr $valid
        | exact known_run.mp $valid
        | exact element_known $valid
        | exact InputInventory.subscriptType_known $A $valid
        | exact InputInventory.rangeReference_known $valid (by assumption)
        | exact known_run.mpr (element_known $valid)
        | exact known_run.mpr (known_run.mp $valid)
        | exact True.intro
        | dsimp only [Next, placeOK]
        | split
      · rename_i selected _ _
        exact fieldMode_known (fieldOf_known $A $valid selected)
      · rename_i selected _
        exact fieldMode_known (fieldOf_known $A $valid selected)
    · exact returnsPure $valid))

/-- One step of a place's walk agrees in the two runs at a known
accumulator, and keeps it known. -/
syntax "place_step " term:max : tactic
macro_rules
  | `(tactic| place_step $A) => `(tactic| (
    rintro st _ ⟨⟨mt, root⟩, ok, k⟩ valid
    change KnownMT _ mt at valid
    refine ⟨?_, ?_⟩
    · dsimp only
      repeat' first
        | with_reducible rfl
        | simp only [isWindow_eq $A valid, measuresOf_eq $A valid, fieldOf_eq $A valid,
            fieldMode_eq $A valid, InputInventory.subscriptFault_eq $A valid,
            InputInventory.hasPages_eq $A valid, InputInventory.hasSegments_eq $A valid,
            InputInventory.subscriptType_eq $A valid,
            InputInventory.rangeReference_eq $A valid, ($A).element _ valid]
        | split
    · place_step_known $A valid))

theorem baseKnown {p : PlaceW} {found : Found} {start : PlaceTy} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) (get : lookup cx.sc (placeBaseUse p pt) = .ok found)
    (initial : foundTy cx found = some start) : KnownMT key start.mt := by
  unfold foundTy at initial
  split at initial
  · split at initial
    · cases initial
      exact R.constParamKnown _
    · split at initial
      · rename_i lt hlt
        cases initial
        exact L.lookup hlt
      · cases initial
  · cases initial
    exact constMode_known (R.namedConst (placeBaseUse p pt) rfl _ _ _ get).2
  · cases initial

theorem baseEq {p : PlaceW} {found : Found} (R : Reads key a cx.sc ia cx.inv)
    (get : lookup cx.sc (placeBaseUse p pt) = .ok found) :
    foundTy (lift a ia cx) found = foundTy cx found := by
  rcases found with l | ⟨t, cls⟩
  · simp only [foundTy, lift_sc, lift_localTy, R.constParam]
  · rcases t with n | ⟨r, dv⟩ | ⟨r, dv, v⟩ | ⟨n, dom⟩
    · rfl
    · rcases r with ⟨mm, nn⟩ | n
      · cases cls
        case namedConst =>
          simp only [foundTy, lift_sc, (R.namedConst (placeBaseUse p pt) rfl mm nn dv get).1]
        all_goals rfl
      · rfl
    · rfl
    · rfl

set_option maxHeartbeats 3000000 in
theorem walkKnown {p : PlaceW} {how : PlaceUse} {offs : List (List (Option MT))} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    Returns (walkTy cx pt p how offs) (WhenSome fun pl => KnownMT key pl.mt) := by
  have A := R.inv
  unfold walkTy
  dsimp only
  split
  · repeat' first
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact True.intro
      | split
  rename_i found get
  split
  · exact returnsPure True.intro
  rename_i start initial
  have base : KnownMT key start.mt := baseKnown R L get initial
  refine returnsBind (returnsLoop (P := placeOK key) base ?_) ?_
  · rintro step _ ⟨⟨mt, root⟩, ok, k⟩ valid
    change KnownMT key mt at valid
    place_step_known A valid
  · rintro ⟨pl, ok, k⟩ h
    apply returnsPure
    split
    · exact h
    · exact True.intro

set_option maxHeartbeats 3000000 in
theorem walkEq {p : PlaceW} {how : PlaceUse} {offs : List (List (Option MT))} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    walkTy (lift a ia cx) pt p how offs = walkTy cx pt p how offs := by
  have A := R.inv
  unfold walkTy
  simp only [lift_sc, lift_inv, R.single (placeBaseUse p pt) rfl, noteEq R.std, R.m]
  split
  · rfl
  rename_i found get
  rw [baseEq R get]
  split
  · rfl
  rename_i s0 initial
  congr 1
  exact loop_congr (P := placeOK key) (baseKnown R L get initial) (by place_step A)

theorem readEq {p : PlaceW} {offs : List (List (Option MT))} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) : placeReadTy (lift a ia cx) pt p offs = placeReadTy cx pt p offs := by
  simp only [placeReadTy, walkEq R L]

theorem borrowEq {p : PlaceW} {offs : List (List (Option MT))} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) : borrowTy (lift a ia cx) pt p offs = borrowTy cx pt p offs := by
  have A := R.inv
  have known : ∀ (q : PlaceW) (how : PlaceUse) (os : List (List (Option MT))) t r,
      (Id.run ((walkTy cx pt q how os).run {})).1 = some ⟨.owned t, r⟩ → Known key t := by
    intro q how os t r h
    have k := (walkKnown (pt := pt) (p := q) (how := how) (offs := os) R L).run {}
    change ((walkTy cx pt q how os).run {}).1 = _ at h
    rw [h] at k
    exact k
  simp only [borrowTy, walkEq R L, lift_inv]
  repeat' first
    | with_reducible rfl
    | rw [judgeMsr1Borrow_eq A (known _ _ _ _ _ ‹_›)]
    | split

mutual
theorem offsetEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    (w : Modules.AtomW) → offsetTy (lift a ia cx) pt w = offsetTy cx pt w
  | .lit .. => by simp only [offsetTy, lift_sc, R.d]
  | .read p => by simp only [offsetTy, offsetsEq R L p, readEq R L]
  | .move p => by simp only [offsetTy, offsetsEq R L p, readEq R L]
  | .borrow p => by simp only [offsetTy, offsetsEq R L p, borrowEq R L]

theorem offsetsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    (p : Modules.PlaceW) → placeOffsets (lift a ia cx) pt p = placeOffsets cx pt p
  | ⟨_, steps, _⟩ => by simp only [placeOffsets, stepsEq R L steps]

theorem stepsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    (steps : List Modules.PStep) → stepsOffsets (lift a ia cx) pt steps = stepsOffsets cx pt steps
  | [] => by simp only [stepsOffsets]
  | st :: rest => by simp only [stepsOffsets, stepEq R L st, stepsEq R L rest]

theorem stepEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    (st : Modules.PStep) → stepOffsets (lift a ia cx) pt st = stepOffsets cx pt st
  | .index i => by simp only [stepOffsets, offsetEq R L i]
  | .range lo hi => by simp only [stepOffsets, offsetEq R L lo, offsetEq R L hi]
  | .field _ => by simp only [stepOffsets]
  | .payload _ _ => by simp only [stepOffsets]
  | .referent => by simp only [stepOffsets]
end

theorem placeKnown {p : PlaceW} {how : PlaceUse} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    Returns (placeTy cx pt p how) (WhenSome fun pl => KnownMT key pl.mt) := by
  unfold placeTy
  exact returnsAfter fun _ => walkKnown R L

theorem placeEq {p : PlaceW} {how : PlaceUse} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    placeTy (lift a ia cx) pt p how = placeTy cx pt p how := by
  simp only [placeTy, offsetsEq R L, walkEq R L]

theorem CallReads.targsFns {b : NameScope} {c : CallW} (C : CallReads key a b pt c) :
    writtenFns a pt c.site c.targs = writtenFns b pt c.site c.targs := by
  simp only [writtenFns, C.targsRead]

theorem CallReads.targsMismatch {b : NameScope} {c : CallW} (C : CallReads key a b pt c)
    (ks : List L3.Kind) :
    kindMismatch a pt c.site c.targs ks = kindMismatch b pt c.site c.targs ks := by
  simp only [kindMismatch, C.targsKinds]

theorem CallReads.bareFns {b : NameScope} {c : CallW} (C : CallReads key a b pt c) :
    writtenFns a pt c.site c.bare = writtenFns b pt c.site c.bare := by
  simp only [writtenFns, C.bareRead]

/-! ## Atoms -/

/-- A literal's suffix is among the declaration's written types. -/
def AtomSrc (d : Modules.DeclView) (pt : Point) : AtomW → Prop
  | .lit _ w site => w.isEmpty = false → (pt, w, site) ∈ rawItems d
  | _ => True

theorem elabEq (R : Reads key a cx.sc ia cx.inv) {w : TyW} {s : Site}
    (mem : (pt, w, s) ∈ rawItems cx.sc.d) : (lift a ia cx).elab pt s w = cx.elab pt s w := by
  simp only [TCtx.elab, lift_sc, R.written _ _ _ mem]

theorem suffixKnown {w : TyW} {s : Site} (R : Reads key a cx.sc ia cx.inv)
    (mem : (pt, w, s) ∈ rawItems cx.sc.d) :
    Returns (cx.elab pt s w) (WhenSome (Known key)) := by
  unfold TCtx.elab
  split
  · exact returnsPure (R.writtenKnown _ _ _ mem _ (by assumption))
  · exact returnsAfter fun _ => returnsPure True.intro
  · exact returnsPure True.intro

/-- The type TYPE-8 judges a header or field type by. -/
theorem formEq (R : Reads key a cx.sc ia cx.inv) {w : TyW} {s : Site}
    (mem : (pt, w, s) ∈ rawItems cx.sc.d) : (lift a ia cx).form pt s w = cx.form pt s w := by
  simp only [TCtx.form, formTy, lift_sc, R.written _ _ _ mem, R.shapes _ _ _ mem]

theorem formKnown {w : TyW} {s : Site} (R : Reads key a cx.sc ia cx.inv)
    (mem : (pt, w, s) ∈ rawItems cx.sc.d) :
    Returns (cx.form pt s w) (WhenSome (Known key)) := by
  have known : ∀ t, formTy cx.sc pt s w = .ok t → Known key t := by
    intro t read
    unfold formTy at read
    cases e : elabTy cx.sc pt s w with
    | ok u =>
      rw [e] at read
      cases read
      exact R.writtenKnown _ _ _ mem _ e
    | error r =>
      rw [e] at read
      cases r with
      | none => exact R.shapesKnown _ _ _ mem _ read
      | some => cases read
  unfold TCtx.form
  split
  · exact returnsPure (known _ (by assumption))
  · exact returnsAfter fun _ => returnsPure True.intro
  · exact returnsPure True.intro

set_option maxHeartbeats 1000000 in
theorem atomKnown {x : AtomW} (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (src : AtomSrc cx.sc.d pt x) :
    Returns (atomTy cx pt x) (WhenSome (KnownMT key)) := by
  cases x with
  | lit text suffix site =>
    rw [atomTy]
    split
    · exact returnsPure known_unit
    · rename_i hne
      refine returnsBind (suffixKnown R (src (by simpa using hne))) fun ty good => ?_
      repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | exact True.intro
        | exact known_param _
        | assumption
        | dsimp only [WhenSome, KnownMT] at *
        | split
  | read p | move p | borrow p =>
    rw [atomTy, offsetTy]
    refine returnsAfter fun _ => ?_
    first | unfold placeReadTy | unfold borrowTy
    all_goals repeat' first
      | with_reducible refine returnsBind (walkKnown R L) (fun pl good => ?_)
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact True.intro
      | assumption
      | (apply known_run.mp; assumption)
      | dsimp only [WhenSome, KnownMT] at *
      | split

set_option maxHeartbeats 1000000 in
theorem atomEq {x : AtomW} (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (src : AtomSrc cx.sc.d pt x) :
    atomTy (lift a ia cx) pt x = atomTy cx pt x := by
  cases x with
  | lit text suffix site =>
    simp only [atomTy]
    split
    · rfl
    · rename_i hne
      rw [elabEq R (src (by simpa using hne))]
      all_goals rfl
  | read p | move p | borrow p => simp only [atomTy, offsetEq R L]

/-! ## Congruences of runs -/

theorem bind_left {m m' : TM α} {k : α → TM β} (h : m = m') : m >>= k = m' >>= k := by rw [h]

theorem bind_right {m : TM α} {k l : α → TM β} (h : ∀ x, k x = l x) : m >>= k = m >>= l := by
  rw [funext h]

theorem bind_both {m m' : TM α} {k l : α → TM β} (h : m = m') (h' : ∀ x, k x = l x) :
    m >>= k = m' >>= l := by
  rw [h, funext h']

theorem forIn_congr_mem {xs : List γ} {init : β} {f g : γ → β → TM (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ y, f x y = g x y) : forIn xs init f = forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, h x List.mem_cons_self init]
    refine bind_right fun r => ?_
    cases r with
    | done => rfl
    | yield y => exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem mapM_congr_mem {δ : Type} {xs : List γ} {f g : γ → Option δ} (h : ∀ x ∈ xs, f x = g x) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem filterMap_congr_mem {δ : Type} {xs : List γ} {f g : γ → Option δ} (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mapM_mem {δ : Type} {f : γ → Option δ} :
    ∀ {xs : List γ} {ys : List δ}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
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

/-! ## Arguments -/

variable {c : CallW}

theorem checkArgsEq {formals : List (String × MT)} {row : List Modules.STok}
    {args : List (String × AtomW)} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) (atoms : ∀ x ∈ args, AtomSrc cx.sc.d pt x.2) :
    checkArgs (lift a ia cx) pt formals row args = checkArgs cx pt formals row args := by
  unfold checkArgs
  first
    | refine bind_left (forIn_congr_mem fun x hx y => ?_)
    | refine forIn_congr_mem fun x hx y => ?_
  obtain ⟨fp, n, x⟩ := x
  have src : AtomSrc cx.sc.d pt x := atoms _ (List.of_mem_zip hx).2
  simp only [atomEq R L src, placeEq R L]

theorem checkOperandsEq {args : List (String × AtomW)} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) (atoms : ∀ x ∈ args, AtomSrc cx.sc.d pt x.2) :
    checkOperands (lift a ia cx) pt args = checkOperands cx pt args := by
  unfold checkOperands
  first
    | refine bind_left (forIn_congr_mem fun x hx y => ?_)
    | refine forIn_congr_mem fun x hx y => ?_
  obtain ⟨n, x⟩ := x
  have src : AtomSrc cx.sc.d pt x := atoms _ hx
  simp only [atomEq R L src]

theorem operandsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) :
    operandTypes (lift a ia cx) pt c = operandTypes cx pt c := by
  unfold operandTypes
  exact mapM_congr_mem fun x hx => by simp only [atomEq R L (atoms x hx)]

theorem boundFaultsEq (A : Agree key ia cx.inv) {xs : List XArg}
    (h : ∀ t ∈ XArg.types xs, Known key t) (site : Site) (ps : List XParam) :
    boundFaults (lift a ia cx) site ps xs = boundFaults cx site ps xs := by
  unfold boundFaults
  apply filterMap_congr_mem
  rintro ⟨p, x⟩ hx
  rcases p with ⟨n, b⟩ | ⟨n, u⟩ | ⟨n, sig⟩ <;> rcases x with t | ca | ⟨q, items⟩ | k | ⟨r, args, o⟩
  all_goals try rfl
  have ht : Known key t := h t (List.mem_filterMap.mpr ⟨_, (List.of_mem_zip hx).2, rfl⟩)
  simp only [lift_inv, lift_bounds, InputInventory.admits_eq A ht]

theorem CallReads.boundsEq (C : CallReads key a cx.sc pt c) (A : Agree key ia cx.inv) (ps : List XParam) :
    writtenBoundFaults (lift a ia cx) pt c.site ps c.targs = writtenBoundFaults cx pt c.site ps c.targs := by
  unfold writtenBoundFaults
  simp only [lift_sc, C.targsJudged]
  cases judged : judgedArgs cx.sc pt c.site c.targs with
  | none => rfl
  | some xs => exact boundFaultsEq A (C.targsJudgedKnown xs judged) c.site ps

/-! ## Signatures -/

theorem sigMaps {sa sb : NameScope} {ps rs : List Param}
    (h : ∀ x ∈ ps ++ rs, paramMT sa x = paramMT sb x) (σ : List Ty) (ρ : List CArg) (φ : List FnTy)
    (row : List Modules.STok) :
    ({ params := ps.map fun x => (x.name, (paramMT sa x).subst σ ρ φ),
       results := rs.map fun x => (paramMT sa x).subst σ ρ φ, row := row } : CallSig) =
    { params := ps.map fun x => (x.name, (paramMT sb x).subst σ ρ φ),
      results := rs.map fun x => (paramMT sb x).subst σ ρ φ, row := row } := by
  congr 1
  · exact List.map_congr_left fun x hx => by simp only [h x (List.mem_append_left _ hx)]
  · exact List.map_congr_left fun x hx => by simp only [h x (List.mem_append_right _ hx)]

def Results (key : DeclId → Prop) (ms : List MT) : Prop := ∀ m ∈ ms, KnownMT key m

theorem resultOne {m : MT} (h : KnownMT key m) : Results key [m] := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact h

theorem substResults {sc : NameScope} {rs : List Param} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (sig : ∀ x ∈ rs, KnownMT key (paramMT sc x)) (args : ∀ u ∈ σ, Known key u) :
    Results key (rs.map fun x => (paramMT sc x).subst σ ρ φ) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact KnownMT.subst (sig x hx) args

theorem sourceSigEq (R : Reads key a cx.sc ia cx.inv) {m : Modules.ModId} {f : Modules.FileId}
    {d : Modules.DeclView}
    (S : SigReads key (NameScope.of cx.sc.pr cx.sc.l3 a.p m f d)
      (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    sourceSig (lift a ia cx) m f d σ ρ φ = sourceSig cx m f d σ ρ φ := by
  simp only [sourceSig, lift_sc, R.pr, R.l3]
  exact sigMaps S.sig σ ρ φ d.header.row

theorem formalEq (R : Reads key a cx.sc ia cx.inv) {g : Modules.Generic}
    (hg : g ∈ cx.sc.d.header.generics) : formalSig (lift a ia cx) g = formalSig cx g := by
  unfold formalSig
  split
  · rename_i s hs
    have h := R.formals g hg s hs
    simp only [lift_sc]
    congr 1
    · exact List.map_congr_left fun x hx => by simp only [h x (List.mem_append_left _ hx)]
    · exact List.map_congr_left fun x hx => h x (List.mem_append_right _ hx)
  · rfl

theorem formalKnown (R : Reads key a cx.sc ia cx.inv) {g : Modules.Generic}
    (hg : g ∈ cx.sc.d.header.generics) : Results key (formalSig cx g).results := by
  unfold formalSig
  split
  · rename_i s hs
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact R.formalsKnown g hg s hs x hx
  · exact fun _ h => nomatch h

theorem memberAppEq {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib)
    (r : Modules.DeclRef) (c : CallW) (pt : Point) : memberApp a r c pt = memberApp b r c pt := by
  simp only [memberApp, introductionOf, R.intros, R.d]

theorem memberEq (R : Reads key a cx.sc ia cx.inv) {r : Modules.DeclRef} {iface : Modules.DeclView}
    {name : String} (M : MemberReads key a cx.sc r iface) :
    memberCall (lift a ia cx) pt c r iface name = memberCall cx pt c r iface name := by
  unfold memberCall
  simp only [lift_sc, R.d, memberAppEq R]
  split
  · rfl
  · rename_i mem hm
    have hmem := List.mem_of_find?_eq_some hm
    cases hs : scopeOf cx.sc r iface with
    | none => simp only [M.miss hs]
    | some isb =>
      obtain ⟨isa, ha, same⟩ := M.hit isb hs
      simp only [ha]
      cases memberApp cx.sc r c pt with
      | error rej => rfl
      | ok x =>
        obtain ⟨i, g⟩ := x
        dsimp only
        rw [sigMaps (same mem hmem)]

theorem memberKnown {r : Modules.DeclRef} {iface : Modules.DeclView} {name : String}
    (M : MemberReads key a cx.sc r iface) :
    Returns (memberCall cx pt c r iface name) (WhenSome fun s : CallSig => Results key s.results) := by
  unfold memberCall
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  rename_i mem hm
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  · rename_i i g isc app scopedAt
    refine returnsPure (substResults (M.known isc scopedAt mem (List.mem_of_find?_eq_some hm)) ?_)
    intro u hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hu
    exact known_param _
  · exact returnsPure True.intro

/-! ## Callees -/

theorem typeCalleeEq {b : NameScope} {q : Modules.Path} {member : Option String} {s : Site}
    (hl : lookup a (typeCalleeUse q pt member s) = lookup b (typeCalleeUse q pt member s))
    (hs : a.p.stdRoot = b.p.stdRoot) : typeCallee a pt q member s = typeCallee b pt q member s := by
  simp only [typeCallee, hl, hs]

theorem resolveEq (R : Reads key a cx.sc ia cx.inv) (C : CallReads key a cx.sc pt c) :
    resolveCallee (lift a ia cx) pt c = resolveCallee cx pt c := by
  unfold resolveCallee
  simp only [lift_sc]
  split
  · rename_i h
    rw [typeCalleeEq (C.typeUse h) R.std]
  · rename_i h
    have hf : typeNamed c = false := by simpa [typeNamed] using h
    have hu := C.fnUse hf
    simp only [calleeUse] at hu
    simp only [hu, R.d, R.l3]
    split
    all_goals first
      | rfl
      | rw [C.source hf _ _ _ ‹_›]

theorem resolveOK (C : CallReads key a cx.sc pt c) :
    Returns (resolveCallee cx pt c) (CalleeOK key a cx.sc) := by
  unfold resolveCallee
  dsimp only
  split
  · rename_i h
    have ht : typeNamed c = true := by simpa [typeNamed] using h
    all_goals repeat' first
      | exact returnsPure (C.typed ht _ ‹_›)
      | exact returnsPure True.intro
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split
  · rename_i h
    have hf : typeNamed c = false := by simpa [typeNamed] using h
    all_goals repeat' first
      | exact returnsPure (List.mem_of_find?_eq_some ‹_›)
      | exact returnsPure (C.callee hf _ _ _ _ _ ‹_› ‹_›)
      | exact returnsPure True.intro
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split

/-! ## Constructions and calls -/

theorem variantFault_eq {ib : Inventory} (A : Agree key ia ib) {id : DeclId} (h : key id) :
    variantFault ia c id = variantFault ib c id := by
  cases id <;> simp only [variantFault, A.find _ h]

theorem constructEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (C : CallReads key a cx.sc pt c) (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2)
    {id : DeclId} {v : Option String}
    (ok : key id ∧ L3.constructionHeader a id = L3.constructionHeader cx.sc id) :
    constructionTy (lift a ia cx) pt c id v = constructionTy cx pt c id v := by
  unfold constructionTy constructedTy
  rw [lift_inv, variantFault_eq R.inv ok.1]
  simp only [lift_sc, R.inv.find id ok.1, noteEq R.std, C.bare, C.bareKinds, C.bareFns, ok.2,
    checkOperandsEq R L atoms, checkArgsEq R L atoms]

theorem constructKnown (C : CallReads key a cx.sc pt c) {id : DeclId} {v : Option String}
    (hk : key id) : Returns (constructionTy cx pt c id v) (WhenSome (KnownMT key)) := by
  suffices known : Returns (constructedTy cx pt c id v) (WhenSome (KnownMT key)) by
    unfold constructionTy
    refine returnsBind known fun result ok => ?_
    repeat' first
      | exact returnsPure ok
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split
      | dsimp only
  unfold constructedTy
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | exact returnsPure (known_named.mpr ⟨hk, C.bareKnown _ ‹_›⟩)
    | exact returnsPure True.intro
    | split
    | intro _
    | dsimp only

/-- The type arguments an operation reads are the list's type arguments. -/
theorem opTypes {name : String} {xs : List XArg} {ts : List Ty}
    (h : operationTypes name xs = some ts) : ∀ u ∈ ts, u ∈ XArg.types xs := by
  unfold operationTypes at h
  split at h
  · cases h
    exact fun _ hu => hu
  · cases h

theorem operandKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) {us : List Ty}
    (ops : operandTypes cx pt c = some us) : ∀ u ∈ us, Known key u := by
  intro u hu
  unfold operandTypes at ops
  obtain ⟨x, hx, get⟩ := mapM_mem ops u hu
  try dsimp only at get
  have h : WhenSome (KnownMT key) (Id.run ((atomTy cx pt x.2).run {})).1 :=
    (atomKnown R L (atoms x hx)).run {}
  generalize (Id.run ((atomTy cx pt x.2).run {})).1 = out at h get
  cases out with
  | none => simp at get
  | some m =>
    cases m with
    | owned t =>
      have e : t = u := by simpa [MT.ownedTy?] using get
      subst e
      exact h
    | ref k => simp [MT.ownedTy?] at get
    | unread r => simp [MT.ownedTy?] at get

def CallResult (key : DeclId → Prop) (out : Option (List MT) × Bool) : Prop :=
  WhenSome (Results key) out.1

/-! ## A prelude call's generic arguments -/

theorem inferredEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) (n : String) :
    Prelude.inferredArgs (lift a ia cx) pt c n = Prelude.inferredArgs cx pt c n := by
  unfold Prelude.inferredArgs
  simp only [checkOperandsEq R L atoms]
  repeat' first
    | with_reducible rfl
    | (refine bind_left (forIn_congr_mem fun x hx y => ?_)
       obtain ⟨_, x⟩ := x
       simp only [atomEq R L (atoms _ hx)])
    | split

theorem types_ty (us : List Ty) : XArg.types (us.map XArg.ty) = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    show u :: XArg.types (us.map XArg.ty) = u :: us
    rw [ih]

/-- The first type argument of a nominal names only what the nominal names. -/
theorem firstKnown {w e : Ty} (h : ∃ id rest cs fs, w = .named id (e :: rest) cs fs) (hw : Known key w) :
    Known key e := by
  obtain ⟨id, rest, cs, fs, rfl⟩ := h
  exact (known_named.mp hw).2 _ List.mem_cons_self

set_option maxHeartbeats 800000 in
/-- The arguments the operands of a window or exchange call supply name only
what the operands' types name. -/
theorem operandTypesKnown {name : String} {ts us : List Ty}
    (h : Prelude.operandTypes name ts = some us) (valid : ∀ t ∈ ts, Known key t) :
    ∀ u ∈ us, Known key u := by
  unfold Prelude.operandTypes at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, rest⟩ := h
  have hwd : Known key w := by
    cases ts with
    | nil => cases hw
    | cons x tl =>
      cases hw
      exact valid _ List.mem_cons_self
  have last {x : Ty} (hx : ts.getLast? = some x) : Known key x := by
    obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.mp hx
    exact valid x (by rw [e]; exact List.mem_append_right _ (List.mem_singleton_self x))
  intro u hu
  revert rest
  repeat' split
  all_goals intro rest
  all_goals try simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rest
  all_goals first
    | (subst rest
       obtain rfl := List.mem_singleton.mp hu
       exact hwd)
    | (obtain ⟨x, hx, rfl⟩ := rest
       rcases List.mem_cons.mp hu with rfl | hu
       · exact hwd
       · obtain rfl := List.mem_singleton.mp hu
         first
           | exact firstKnown (Scope.headShape hx) hwd
           | exact last hx)
    | (obtain ⟨b, hb, x, hx, rfl⟩ := rest
       obtain rfl := List.mem_singleton.mp hu
       exact firstKnown (Scope.headShape hx) (firstKnown (Scope.contentShape hb) hwd))

set_option maxHeartbeats 1600000 in
/-- The generic arguments a prelude call's operands supply name only
nominals in `key` [OP-10, OP-11]. -/
theorem inferredKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) (n : String) :
    Returns (Prelude.inferredArgs cx pt c n) (WhenSome fun xs => ∀ t ∈ XArg.types xs, Known key t) := by
  unfold Prelude.inferredArgs
  try dsimp only
  split
  · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
  try dsimp only
  refine returnsBind (returnsLoop (P := fun (st : List Ty × Bool) => ∀ t ∈ st.1, Known key t)
    (fun _ h => nomatch h) ?_) ?_
  · rintro ⟨_, x⟩ hx ⟨ts, typed⟩ hts
    try dsimp only
    refine returnsBind (atomKnown R L (atoms _ hx)) fun out h => ?_
    cases out with
    | none => exact returnsPure hts
    | some m =>
      have grown (hm : Known key (Prelude.actualType m)) :
          ∀ t ∈ ts ++ [Prelude.actualType m], Known key t := by
        intro t ht
        rcases List.mem_append.mp ht with old | new
        · exact hts t old
        · obtain rfl := List.mem_singleton.mp new
          exact hm
      cases m with
      | unread _ => exact returnsPure hts
      | owned u => exact returnsPure (grown h)
      | ref k =>
        cases k with
        | one u => exact returnsPure (grown h)
        | run p u => exact returnsPure (grown (known_run.mpr h))
  · rintro ⟨ts, typed⟩ hts
    have fit : WhenSome (fun xs : List XArg => ∀ t ∈ XArg.types xs, Known key t)
        ((Prelude.operandTypes n ts).map fun xs => xs.map XArg.ty) := by
      cases h : Prelude.operandTypes n ts with
      | none => exact True.intro
      | some us =>
        show ∀ t ∈ XArg.types (us.map XArg.ty), Known key t
        rw [types_ty]
        exact operandTypesKnown h hts
    repeat' first
      | exact fit
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact True.intro
      | dsimp only
      | split

set_option maxHeartbeats 800000 in
theorem callArgsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (C : CallReads key a cx.sc pt c) (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) (n : String)
    (ps : List XParam) :
    Prelude.callArgs (lift a ia cx) pt c n ps = Prelude.callArgs cx pt c n ps := by
  have A := R.inv
  unfold Prelude.callArgs Prelude.writtenArgs
  simp only [inferredEq R L atoms, lift_sc, C.targs, C.targsMismatch, C.boundsEq A, C.targsFns,
    checkOperandsEq R L atoms]
  split
  · refine bind_congr' (inferredKnown R L atoms n) fun out known => ?_
    cases out with
    | none => rfl
    | some xs =>
      change ∀ t ∈ XArg.types xs, Known key t at known
      try dsimp only
      repeat' first
        | with_reducible rfl
        | rw [boundFaultsEq A known]
        | split
  · rfl

set_option maxHeartbeats 1600000 in
/-- A prelude call's generic arguments, written or supplied by its operands'
types, name only nominals in `key` [OP-10, OP-11]. -/
theorem callArgsKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (C : CallReads key a cx.sc pt c) (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) (n : String)
    (ps : List XParam) :
    Returns (Prelude.callArgs cx pt c n ps)
      (WhenSome fun r => ∀ t ∈ XArg.types r.1, Known key t) := by
  unfold Prelude.callArgs
  split
  · refine returnsBind (inferredKnown R L atoms n) fun out known => ?_
    cases out with
    | none =>
      try dsimp only
      exact returnsPure True.intro
    | some xs =>
      try dsimp only
      split
      · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
      · exact returnsAfter fun _ => returnsPure known
  · unfold Prelude.writtenArgs
    split
    · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
    refine returnsAfter fun _ => ?_
    cases read : (expandArgs cx.sc pt c.site c.targs).1 with
    | none =>
      simp only
      exact returnsAfter fun _ => returnsPure True.intro
    | some xs =>
      simp only
      cases fns : writtenFns cx.sc pt c.site c.targs with
      | none =>
        simp only
        exact returnsAfter fun _ => returnsPure True.intro
      | some φ =>
        simp only
        exact returnsPure (C.targsKnown xs read)

set_option maxHeartbeats 4000000 in
theorem callEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (C : CallReads key a cx.sc pt c) (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) :
    callTy (lift a ia cx) pt c = callTy cx pt c := by
  have A := R.inv
  unfold callTy
  rw [resolveEq R C]
  refine bind_congr' (resolveOK C) fun target ok => ?_
  cases target with
  | none => simp only [checkOperandsEq R L atoms]
  | some target =>
    cases target with
    | construct id v => simp only [constructEq R L C atoms ok]
    | op name =>
      simp only [checkOperandsEq R L atoms, C.targs, C.targsKinds, operandsEq R L atoms, lift_sc, lift_inv, lift_bounds]
      cases ops : operandTypes cx pt c with
      | none => rfl
      | some us => simp only [R.ops cx.bounds name _ us (operandKnown R L atoms ops)]
    | member r iface name =>
      simp only [memberEq R ok, lift_sc, R.d, checkArgsEq R L atoms, checkOperandsEq R L atoms]
    | formal g => simp only [lift_sc, R.d, formalEq R ok, checkArgsEq R L atoms]
    | prelude n =>
      simp only [lift_sc, R.d, callArgsEq R L C atoms, checkOperandsEq R L atoms, checkArgsEq R L atoms]
      repeat' first
        | with_reducible rfl
        | split
    | source m f d =>
      have S : SigReads key (NameScope.of cx.sc.pr cx.sc.l3 a.p m f d)
          (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d := ok
      simp only [lift_sc, R.l3, R.pr, R.d, S.params, C.targs, C.targsMismatch, C.boundsEq A, C.targsFns, checkOperandsEq R L atoms,
        checkArgsEq R L atoms, sourceSigEq R S]
      repeat' first
        | with_reducible rfl
        | split

set_option maxHeartbeats 4000000 in
theorem callKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (C : CallReads key a cx.sc pt c) (atoms : ∀ x ∈ c.args, AtomSrc cx.sc.d pt x.2) :
    Returns (callTy cx pt c) (CallResult key) := by
  unfold callTy
  refine returnsBind (resolveOK C) fun target ok => ?_
  cases target with
  | none => exact returnsAfter fun _ => returnsPure True.intro
  | some target =>
    cases target with
    | construct id v =>
      refine returnsBind (constructKnown C ok.1) fun r hr => returnsPure ?_
      cases r with
      | none => exact True.intro
      | some m => exact resultOne hr
    | op name =>
      refine returnsAfter fun _ => ?_
      try dsimp only
      split
      · exact returnsAfter fun _ => returnsPure True.intro
      cases list : (expandArgs cx.sc pt c.site c.targs).1.bind (operationTypes name) with
      | none =>
        simp only
        exact returnsPure True.intro
      | some targs =>
        obtain ⟨xs, read, written⟩ := Option.bind_eq_some_iff.mp list
        simp only
        cases ops : operandTypes cx pt c with
        | none =>
          simp only
          exact returnsPure True.intro
        | some us =>
          simp only
          refine returnsPure ?_
          change WhenSome (Results key)
            ((opRowType cx.inv cx.bounds name targs us).map fun u => [MT.owned u])
          cases get : opRowType cx.inv cx.bounds name targs us with
          | none => exact True.intro
          | some t =>
            refine resultOne (R.opsKnown _ _ _ _ _ get ?_)
            intro u hu
            rcases List.mem_append.mp hu with ty | val
            · exact C.targsKnown xs read u (opTypes written u ty)
            · exact operandKnown R L atoms ops u val
    | member r iface name =>
      refine returnsBind (memberKnown ok) fun result hres => ?_
      cases result with
      | none => exact returnsAfter fun _ => returnsPure True.intro
      | some s =>
        repeat' first
          | exact hres
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | dsimp only
          | split
    | formal g =>
      have result := formalKnown R ok (g := g)
      repeat' first
        | exact result
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | dsimp only
        | split
    | prelude n =>
      dsimp only
      split
      · rename_i f hf
        split
        · exact returnsAfter fun _ => returnsPure True.intro
        · refine returnsBind (callArgsKnown R L C atoms n _) fun out known => ?_
          cases out with
          | none =>
            try dsimp only
            exact returnsPure True.intro
          | some r =>
            obtain ⟨xs, φ⟩ := r
            change ∀ t ∈ XArg.types xs, Known key t at known
            try dsimp only
            exact returnsAfter fun _ => returnsPure (substResults (R.preludeKnown n f hf) known)
      · exact returnsAfter fun _ => returnsPure True.intro
    | source m f d =>
      have S : SigReads key (NameScope.of cx.sc.pr cx.sc.l3 a.p m f d)
          (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d := ok
      dsimp only
      repeat' first
        | exact substResults S.known (C.targsKnown _ ‹_›)
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | exact True.intro
        | dsimp only
        | split

/-! ## Expressions -/

/-- What an expression written at `pt` reads. -/
structure ExprSrc (key : DeclId → Prop) (a b : NameScope) (pt : Point) (e : ExprW) : Prop where
  atoms : ∀ x ∈ e.atoms, AtomSrc b.d pt x
  calls : ∀ c, e = .call c → CallReads key a b pt c

theorem ExprSrc.args {b : NameScope} (E : ExprSrc key a b pt (.call c)) :
    ∀ x ∈ c.args, AtomSrc b.d pt x.2 :=
  fun x hx => E.atoms x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem exprEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {e : ExprW}
    (E : ExprSrc key a cx.sc pt e) : exprTy (lift a ia cx) pt e = exprTy cx pt e := by
  have A := R.inv
  cases e with
  | atom x => exact atomEq R L (E.atoms x List.mem_cons_self)
  | «infix» op l r site =>
    have hl := E.atoms l List.mem_cons_self
    have hr := E.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [exprTy, atomEq R L hl, atomEq R L hr]
    refine bind_congr' (atomKnown R L hl) fun x kx => bind_congr' (atomKnown R L hr) fun y ky => ?_
    split
    · rename_i u w
      have ku : Known key u := kx
      have kw : Known key w := ky
      have row := R.ops cx.bounds op [] [u, w] (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ku
        · exact kw)
      simp only [lift_inv, lift_bounds, InputInventory.eqVerdict_eq A ku, row]
    · rfl
  | call c => simp only [exprTy, callEq R L (E.calls c rfl) E.args]

theorem exprKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {e : ExprW}
    (E : ExprSrc key a cx.sc pt e) : Returns (exprTy cx pt e) (WhenSome (KnownMT key)) := by
  cases e with
  | atom x => exact atomKnown R L (E.atoms x List.mem_cons_self)
  | call c =>
    rw [exprTy]
    refine returnsBind (callKnown R L (E.calls c rfl) E.args) ?_
    rintro ⟨out, flag⟩ ok
    dsimp only
    split
    · exact returnsPure (ok _ List.mem_cons_self)
    · exact returnsPure True.intro
  | «infix» op l r site =>
    rw [exprTy]
    have hl := E.atoms l List.mem_cons_self
    have hr := E.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)
    refine returnsBind (atomKnown R L hl) fun x left =>
      returnsBind (atomKnown R L hr) fun y right => ?_
    split
    · rename_i u w
      split
      · exact returnsAfter fun _ => returnsPure True.intro
      · refine returnsPure ?_
        cases get : opRowType cx.inv cx.bounds op [] [u, w] with
        | none => exact True.intro
        | some t =>
          refine R.opsKnown _ op [] [u, w] t get ?_
          intro z hz
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact left
          · exact right
    · exact returnsPure True.intro

/-! ## Statements -/

theorem binderListEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {xs : List String} (E : ExprSrc key a cx.sc pt (.call c)) :
    binderListTy (lift a ia cx) pt xs c = binderListTy cx pt xs c := by
  simp only [binderListTy, callEq R L (E.calls c rfl) E.args]

theorem binderListKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {xs : List String} (E : ExprSrc key a cx.sc pt (.call c)) :
    Returns (binderListTy cx pt xs c) (Results key) := by
  unfold binderListTy
  refine returnsBind (callKnown R L (E.calls c rfl) E.args) ?_
  rintro ⟨out, flag⟩ valid
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact valid
    | exact fun _ h => nomatch h
    | dsimp only
    | split

theorem rootGivenEq {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) (pt : Point) (p : PlaceW)
    (borrowed : Bool) : rootGiven a pt p borrowed = rootGiven b pt p borrowed := by
  simp only [rootGiven, placeBaseUse, R.singleMk]

theorem crossedEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) (p : PlaceW) :
    crossed (lift a ia cx) pt p = crossed cx pt p := by
  simp only [crossed, placeEq R L]

theorem exprGivenEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) (selected : Bool)
    (e : ExprW) : exprGiven (lift a ia cx) pt selected e = exprGiven cx pt selected e := by
  rcases e with (_ | p | p | p) | _ | _ <;> simp only [exprGiven, lift_sc, rootGivenEq R, crossedEq R L]

theorem rebindsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) (i : Nat) (s : StmtW) :
    rebinds (lift a ia cx) i s = rebinds cx i s := by
  unfold rebinds
  simp only [exprGivenEq R L, lift_sc, rootGivenEq R, R.d]

theorem barriersEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    bodyBarriers (lift a ia cx) = bodyBarriers cx := by
  simp only [bodyBarriers, lift_sc, R.d, rebindsEq R L]

/-- The conditions of SET-1 on a target, read in the restricted scope. -/
theorem setConditionsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (target : PlaceW) (pl : PlaceTy) (live : Bool) :
    setConditions (lift a ia cx) pt target pl live = setConditions cx pt target pl live := by
  have root : writableRooted (lift a ia cx) pt target pl = writableRooted cx pt target pl := by
    obtain ⟨mt, root⟩ := pl
    cases root <;> simp only [writableRooted, lift_sc, R.d, rootGivenEq R, barriersEq R L]
  unfold setConditions
  rw [root]

theorem writesEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    judgeWrites (lift a ia cx) = judgeWrites cx := by
  have through : writtenThrough (lift a ia cx) = writtenThrough cx := by
    funext w
    simp only [writtenThrough, lift_sc, rootGivenEq R, lift_locals]
  have fault : barrierFault (lift a ia cx) = barrierFault cx := by
    funext settled w
    simp only [barrierFault, through, lift_sc, R.d]
  simp only [judgeWrites, writeFaults, through, fault, barriersEq R L]

theorem assignEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {target : PlaceW} {e : ExprW} {live : Bool} (E : ExprSrc key a cx.sc pt e) :
    assignTy (lift a ia cx) pt target e live = assignTy cx pt target e live := by
  simp only [assignTy, exprEq R L E, placeEq R L, setConditionsEq R L]

theorem jumpEq (R : Reads key a cx.sc ia cx.inv) {i : Nat} {label : Option String} {site : Site} :
    jumpTy (lift a ia cx) i label site = jumpTy cx i label site := by
  simp only [jumpTy, lift_sc, R.singleMk, R.d]

theorem returnsIf {p : Prop} [Decidable p] {yes no : TM α} {P : α → Prop}
    (left : Returns yes P) (right : Returns no P) : Returns (if p then yes else no) P := by
  split <;> assumption

/-- The type a match selects by is its scrutinee's or that one's referent. -/
theorem selectionKnown {inv : Inventory} {e : Modules.ExprW} {m : Option MT} {t : Ty} {through : Bool}
    (h : WhenSome (KnownMT key) m) (eq : m.bind (selection inv e) = some (t, through)) : Known key t := by
  rcases m with _ | (u | (u | ⟨p, u⟩) | r)
  · cases eq
  · simp only [Option.bind_some, selection, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    exact h
  · simp only [Option.bind_some, selection] at eq
    split at eq
    · simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, _⟩ := eq
      exact h
    · cases eq
  · cases eq
  · cases eq

theorem armKnown {m : MT} (h : KnownMT key m) (through : Bool) : KnownMT key (armMode through m) := by
  cases m with
  | owned t => cases through <;> exact h
  | ref k => exact h
  | unread r => trivial

theorem enumOf_eq {ib : Inventory} (A : Agree key ia ib) {t : Ty} (h : Known key t) :
    enumOf ia t = enumOf ib t := by
  cases t with
  | named d ts cs fs => simp only [enumOf, A.find d (known_named.mp h).1]
  | _ => rfl

theorem selection_eq {ib : Inventory} (A : Agree key ia ib) {e : ExprW} {m : MT} (h : KnownMT key m) :
    selection ia e m = selection ib e m := by
  rcases m with u | (u | ⟨p, u⟩) | r
  · rfl
  · have ku : Known key u := h
    simp only [selection, enumOf_eq A ku]
  · rfl
  · rfl

theorem selectionEq {ib : Inventory} (A : Agree key ia ib) {e : ExprW} {m : Option MT}
    (h : WhenSome (KnownMT key) m) : m.bind (selection ia e) = m.bind (selection ib e) := by
  cases m with
  | none => rfl
  | some m => exact selection_eq A h

theorem atomicInputs (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {scope : List Nat} {hs : List Modules.HandleW}
    (E : ∀ h ∈ hs, ExprSrc key a cx.sc (some i) (.atom (.borrow h.source))) :
    atomicTy (lift a ia cx) i scope hs = atomicTy cx i scope hs ∧
      Returns (atomicTy cx i scope hs) (KnownLocals key) := by
  induction hs with
  | nil =>
    refine ⟨by simp only [atomicTy], ?_⟩
    rw [atomicTy]
    exact returnsPure KnownLocals.nil
  | cons h hs ih =>
    have first := E h List.mem_cons_self
    obtain ⟨same, known⟩ := ih fun x hx => E x (List.mem_cons_of_mem _ hx)
    refine ⟨by simp only [atomicTy, exprEq R L first, same], ?_⟩
    rw [atomicTy]
    refine returnsBind (exprKnown R L first) fun m ok => returnsBind known fun rest valid => ?_
    split
    · rename_i t eq
      obtain ⟨n, rfl⟩ := atomicState_source eq
      have state : Known key t := (known_named.mp ok).2 _ List.mem_cons_self
      refine returnsPure fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state
      · exact valid x hx
    · exact returnsPure valid

set_option maxHeartbeats 2000000 in
theorem matchEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {scope : List Nat} {e : ExprW} {arms : List Modules.ArmW}
    (E : ExprSrc key a cx.sc (some i) e) :
    matchTy (lift a ia cx) i scope e arms = matchTy cx i scope e arms := by
  have A := R.inv
  unfold matchTy
  rw [exprEq R L E]
  refine bind_congr' (exprKnown R L E) fun st kst => ?_
  simp only [lift_inv, lift_bounds, selectionEq A kst, armNameTy, lift_sc, R.singleMk, noteEq R.std]
  cases sel : st.bind (selection cx.inv e) with
  | none => rfl
  | some x =>
    obtain ⟨t, through⟩ := x
    have kt : Known key t := selectionKnown kst sel
    simp only [enumOf_eq A kt, fieldOf_eq A kt, fieldMode_eq A kt]

set_option maxHeartbeats 2000000 in
theorem matchKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {scope : List Nat} {e : ExprW} {arms : List Modules.ArmW}
    (E : ExprSrc key a cx.sc (some i) e) :
    Returns (matchTy cx i scope e arms) (KnownLocals key) := by
  have A := R.inv
  unfold matchTy
  try simp only [bind_pure]
  refine returnsBind (exprKnown R L E) fun out good => ?_
  split
  · rename_i t through eq
    have ht : Known key t := selectionKnown good eq
    try dsimp only
    refine returnsIf (returnsAfter fun _ => ?_) ?_
    all_goals
      refine returnsLoop (P := KnownLocals key) KnownLocals.nil ?_
      intro arm _ prior ok
      try dsimp only
      cases arm.head with
      | variant name binds site =>
        try dsimp only
        generalize enumOf cx.inv t = enumDecl
        split
        · split
          · exact returnsAfter fun _ => returnsPure ok
          · refine returnsAfter fun _ => returnsYield (returnsLoop ok ?_)
            rintro ⟨fld, b⟩ _ acc valid
            try dsimp only
            split
            · rename_i ft ro owner get
              exact returnsPure (valid.append (KnownLocals.one (armKnown (fieldMode_known (fieldOf_known A ht get)) through)))
            · exact returnsAfter fun _ => returnsPure valid
        · exact returnsPure ok
      | _ =>
        repeat' first
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | exact ok
          | dsimp only
          | split
  · exact returnsAfter fun _ => returnsPure KnownLocals.nil

theorem operandOK {id : DeclId} {site : Site} {mt : MT} (ok : KnownMT key mt) :
    Returns (destructureOperand id site mt) (WhenSome (Known key)) := by
  unfold destructureOperand
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact ok
    | exact True.intro
    | dsimp only
    | split

set_option maxHeartbeats 2000000 in
theorem destrEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {scope : List Nat} {site : Site} {q : Modules.Path} {binds : List (String × String)}
    {rest : Bool} {src : PlaceW} (D : DestrReads key a cx.sc (some i) q site) :
    destrTy (lift a ia cx) i scope site q binds rest src = destrTy cx i scope site q binds rest src := by
  have A := R.inv
  have hu := D.use
  simp only [destrUse] at hu
  unfold destrTy
  simp only [placeEq R L, lift_sc, lift_inv, hu, R.std, noteEq R.std]
  refine bind_congr' (placeKnown R L) fun operand kop => ?_
  split
  · rfl
  · rename_i t cls hl
    rcases t with n | ⟨r, dv⟩ | ⟨r, dv, v⟩ | ⟨n, dom⟩ <;> try dsimp only
    all_goals first
      | rw [A.find _ (D.found _ _ _ hl)]
      | rw [A.find _ (A.prelude _)]
    all_goals repeat' first
      | with_reducible rfl
      | (refine bind_congr' (operandOK (by assumption)) fun ty kty => ?_)
      | (refine bind_right fun _ => ?_)
      | simp only [fieldOf_eq A kty, fieldMode_eq A kty]
      | split
  · rfl

theorem destrKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {scope : List Nat} {site : Site} {q : Modules.Path} {binds : List (String × String)}
    {rest : Bool} {src : PlaceW} :
    Returns (destrTy cx i scope site q binds rest src) (KnownLocals key) := by
  have A := R.inv
  unfold destrTy
  refine returnsBind (placeKnown R L) fun start good => ?_
  repeat' first
    | dsimp only [WhenSome] at good
    | with_reducible refine returnsBind (operandOK good) (fun ty valid => ?_)
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact KnownLocals.nil
    | dsimp only
    | split
  intro x hx
  obtain ⟨⟨fld, name⟩, _, selected⟩ := List.mem_filterMap.mp hx
  obtain ⟨⟨ft, ro, owner⟩, get, rfl⟩ := Option.map_eq_some_iff.mp selected
  exact fieldMode_known (fieldOf_known A (by assumption) get)


/-! ## The body -/

/-- What one statement reads of the two scopes. -/
structure StmtReads (key : DeclId → Prop) (a b : NameScope) (i : Nat) (s : StmtW) : Prop where
  expr : ∀ e ∈ s.exprs, ExprSrc key a b (some i) e
  destr : ∀ q bare bs rest src moved, s.kind = .letDestr q bare bs rest src moved →
    DestrReads key a b (some i) q s.site

theorem call_iff (s : StmtW) (c : CallW) : c ∈ s.calls ↔ ExprW.call c ∈ s.exprs := by
  let calls : ExprW → List CallW := fun
    | .call x => [x]
    | _ => []
  have eq : s.calls = s.exprs.flatMap calls := by
    unfold Modules.StmtW.calls Modules.StmtW.exprs
    cases s.kind <;> simp [calls] <;> first
      | rfl
      | (congr 1; funext x; cases x <;> rfl)
      | (split <;> rfl)
  rw [eq, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, get⟩
    cases e <;> simp [calls] at get
    subst_vars
    exact he
  · exact fun he => ⟨.call c, he, List.mem_cons_self⟩

theorem writtenMem {d : Modules.DeclView} {x : Point × TyW × Site} (h : x ∈ d.writtenTypes) :
    x ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))

theorem literalMem {d : Modules.DeclView} {i : Nat} {s : StmtW} {x : AtomW}
    (hs : (i, s) ∈ indexed d.stmts) (hx : x ∈ s.literalAtoms) : AtomSrc d (some i) x := by
  cases x with
  | lit text w site =>
    intro hw
    apply writtenMem
    simp only [Modules.DeclView.writtenTypes]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨(i, s), hs, List.mem_append_left _ ?_⟩
    refine List.mem_filterMap.mpr ⟨.lit text w site, hx, ?_⟩
    simp [hw]
  | _ => trivial

theorem suffixMem {d : Modules.DeclView} {i : Nat} {s : StmtW} {e : ExprW} {x : AtomW}
    (hs : (i, s) ∈ indexed d.stmts) (he : e ∈ s.exprs) (hx : x ∈ e.atoms) :
    AtomSrc d (some i) x :=
  literalMem hs (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hx⟩))

theorem paramMem {d : Modules.DeclView} {x : Param} (h : x ∈ d.header.params ++ d.header.results) :
    (none, x.ty, d.site) ∈ rawItems d := by
  apply writtenMem
  simp only [Modules.DeclView.writtenTypes]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, h, rfl⟩)))))

theorem constGenericMem {d : Modules.DeclView} {g : Modules.Generic} (hg : g ∈ d.header.generics)
    (hk : (g.kind == "const") = true) : (none, g.ty, d.site) ∈ rawItems d := by
  apply writtenMem
  simp only [Modules.DeclView.writtenTypes]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, hk⟩, rfl⟩)))))

theorem fieldMem {d : Modules.DeclView} {f : Modules.FieldView} (hf : f ∈ d.fields) :
    (none, f.ty, f.site) ∈ rawItems d := by
  apply writtenMem
  simp only [Modules.DeclView.writtenTypes]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩))))

theorem formalMem {d : Modules.DeclView} {g : Modules.Generic} {s : Modules.FnSigW} {x : Param}
    (hg : g ∈ d.header.generics) (hs : g.fnSig = some s) (hx : x ∈ s.params ++ s.results) :
    (none, x.ty, d.site) ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨x.ty, ?_, rfl⟩
  refine List.mem_flatMap.mpr ⟨s, List.mem_filterMap.mpr ⟨g, hg, hs⟩, ?_⟩
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem memberMem {d : Modules.DeclView} {mem : Modules.MemberView} {x : Param}
    (hm : mem ∈ d.members) (hx : x ∈ mem.sig.params ++ mem.sig.results) :
    (none, x.ty, mem.site) ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨mem, hm, ?_⟩
  exact List.mem_map.mpr ⟨x.ty, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

/-- A header type root is a raw item at its site. -/
theorem rootMem {d : Modules.DeclView} {root : Site × TyW} (h : root ∈ headerTypeRoots d) :
    (none, root.2, root.1) ∈ rawItems d := by
  unfold headerTypeRoots at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    subst e
    obtain ⟨hg, hk⟩ := List.mem_filter.mp hg
    exact constGenericMem hg hk
  · obtain ⟨⟨site, x, b⟩, hr, e⟩ := List.mem_map.mp h
    subst e
    unfold Modules.DeclView.signatureTypeRoots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hr
      obtain ⟨g, hg, hgs⟩ := List.mem_filterMap.mp hs
      have hx' : x ∈ s.params ++ s.results ∧ site = d.site := by
        rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨y, hy, e⟩ := List.mem_map.mp hx <;> cases e
        · exact ⟨List.mem_append_left _ hy, rfl⟩
        · exact ⟨List.mem_append_right _ hy, rfl⟩
      obtain ⟨hx', rfl⟩ := hx'
      exact formalMem hg hgs hx'
    · obtain ⟨mem, hm, hx⟩ := List.mem_flatMap.mp hr
      have hx' : x ∈ mem.sig.params ++ mem.sig.results ∧ site = mem.site := by
        rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨y, hy, e⟩ := List.mem_map.mp hx <;> cases e
        · exact ⟨List.mem_append_left _ hy, rfl⟩
        · exact ⟨List.mem_append_right _ hy, rfl⟩
      obtain ⟨hx', rfl⟩ := hx'
      exact memberMem hm hx'

theorem Reads.stmt {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) {i : Nat} {s : StmtW}
    (hs : (i, s) ∈ indexed b.d.stmts) : StmtReads key a b i s where
  expr _e he := {
    atoms := fun _x hx => suffixMem hs he hx
    calls := fun c hc => R.calls i c (List.mem_flatMap.mpr
      ⟨(i, s), hs, List.mem_map.mpr ⟨c, (call_iff s c).mpr (hc ▸ he), rfl⟩⟩) }
  destr := R.destrs i s hs

theorem listed {xs : List String} {ms : List MT} {pt : Point} {scope : List Nat}
    (ok : Results key ms) : KnownLocals key ((xs.zip ms).map fun (x, mt) =>
      ((x, pt, .block scope), ({ mt } : LocalTy))) := by
  intro y hy
  obtain ⟨⟨x, m⟩, hm, rfl⟩ := List.mem_map.mp hy
  exact ok m (List.of_mem_zip hm).2

abbrev Pending := List (List Nat × String × Point × List Nat)

def inLoop (a : NameScope) (ia : Inventory) (y : TCtx × Pending) : TCtx × Pending :=
  (lift a ia y.1, y.2)

/-- A run with its result mapped and its state kept. -/
def post (f : α → β) (x : TM α) : TM β := fun s => (f (x s).1, (x s).2)

theorem postBind (f : β → β) (x : TM α) (k : α → TM β) :
    post f (x >>= k) = (x >>= fun a => post f (k a)) := rfl

theorem bindPost (f : α → α) (x : TM α) (k : α → TM β) :
    (post f x >>= k) = (x >>= fun a => k (f a)) := rfl

def stepMap (f : β → β) : ForInStep β → ForInStep β
  | .done b => .done (f b)
  | .yield b => .yield (f b)

theorem sameBind {f : β → β} {x : TM α} {k l : α → TM β} (h : ∀ a, k a = post f (l a)) :
    (x >>= k) = post f (x >>= l) := by
  rw [postBind, show k = (fun a => post f (l a)) from funext h]

theorem loopPost {f : β → β} {P : β → Prop} {xs : List γ} {b0 : β}
    {step : γ → β → TM (ForInStep β)} (h0 : P b0)
    (h : ∀ x ∈ xs, ∀ y, P y →
      step x (f y) = post (stepMap f) (step x y) ∧ Returns (step x y) (Next P)) :
    forIn xs (f b0) step = post f (forIn xs b0 step) := by
  induction xs generalizing b0 with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, (h x List.mem_cons_self b0 h0).1, bindPost, postBind]
    refine bind_congr' (h x List.mem_cons_self b0 h0).2 fun r hr => ?_
    cases r with
    | done => exact hr.elim
    | yield y => exact ih hr fun a ha => h a (List.mem_cons_of_mem _ ha)

def BodyOK (key : DeclId → Prop) (sc : NameScope) (inv : Inventory) (y : TCtx × Pending) : Prop :=
  y.1.sc = sc ∧ y.1.inv = inv ∧ KnownLocals key y.1.locals

theorem bodyLoop {xs : List (Nat × StmtW)}
    {step : Nat × StmtW → TCtx × Pending → TM (ForInStep (TCtx × Pending))}
    (h0 : BodyOK key cx.sc cx.inv (cx, []))
    (h : ∀ x ∈ xs, ∀ y, BodyOK key cx.sc cx.inv y →
      step x (inLoop a ia y) = post (stepMap (inLoop a ia)) (step x y) ∧
        Returns (step x y) (Next (BodyOK key cx.sc cx.inv))) :
    (forIn xs (lift a ia cx, []) step >>= fun r => pure r.1) =
        post (lift a ia) (forIn xs (cx, []) step >>= fun r => pure r.1) ∧
      Returns (forIn xs (cx, []) step >>= fun r => pure r.1)
        (fun c => c.sc = cx.sc ∧ c.inv = cx.inv ∧ KnownLocals key c.locals) := by
  refine ⟨?_, returnsBind (returnsLoop h0 fun x hx y hy => (h x hx y hy).2)
    fun r hr => returnsPure hr⟩
  rw [show ((lift a ia cx, []) : TCtx × Pending) = inLoop a ia (cx, []) from rfl, loopPost h0 h,
    bindPost, postBind]
  rfl

/-! ### References where a value is required -/

theorem exprMTEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {e : ExprW}
    (E : ExprSrc key a cx.sc pt e) : exprMT (lift a ia cx) pt e = exprMT cx pt e := by
  simp only [exprMT, exprEq R L E]

theorem exprMTKnown (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {e : ExprW}
    (E : ExprSrc key a cx.sc pt e) : WhenSome (KnownMT key) (exprMT cx pt e) :=
  (exprKnown R L E).run {}

theorem AtomSrc.expr {b : NameScope} {x : AtomW} (h : AtomSrc b.d pt x) : ExprSrc key a b pt (.atom x) where
  atoms y hy := by
    obtain rfl := List.mem_singleton.mp hy
    exact h
  calls _ h := nomatch h

theorem referentKnown {m : MT} {t : Ty} (h : KnownMT key m) (get : m.referent? = some t) : Known key t := by
  rcases m with u | (u | ⟨p, u⟩) | r
  · obtain rfl : u = t := Option.some.inj get
    exact h
  · obtain rfl : u = t := Option.some.inj get
    exact h
  · obtain rfl : Ty.run p u = t := Option.some.inj get
    exact known_run.mpr h
  · cases get

/-- A row's reference operands are judged alike at known arguments and
operands: every type the judgment asks the row about is known. -/
theorem rowOperandFaults_eq {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) (ctx : List Bound)
    (op : String) (targs : List Ty)
    (xs : List (AtomW × Option MT)) (known : ∀ x ∈ xs, WhenSome (KnownMT key) x.2) :
    rowOperandFaults ia ctx op targs xs = rowOperandFaults ib ctx op targs xs := by
  unfold rowOperandFaults
  cases read : xs.mapM fun x => x.2.bind MT.referent? with
  | none => rfl
  | some ts =>
    have operands : ∀ t ∈ ts, Known key t := by
      intro t ht
      obtain ⟨x, hx, e⟩ := mapM_mem read t ht
      obtain ⟨m, hm, get⟩ := Option.bind_eq_some_iff.mp e
      have k : WhenSome (KnownMT key) x.2 := known x hx
      rw [hm] at k
      exact referentKnown k get
    have bool : Known key Ty.bool := InputInventory.known_bool R.inv
    have table : ∀ t ∈ ts ++ NumTy.all.map NumTy.ty ++ [Ty.bool], Known key t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact operands t ht
        · obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
          cases n <;> exact ModuleTables.known_leaf rfl
      · rw [List.mem_singleton.mp ht]
        exact bool
    have asked (i : Nat) (u : Ty) (hu : Known key u) : ∀ us ∈ (indexed ts).foldr (fun (j, t) rest =>
        (if j == i then [u] else if j == 0 then [t] else ts ++ NumTy.all.map NumTy.ty ++ [Ty.bool]).flatMap
          fun x => rest.map (x :: ·)) [[]], ∀ t ∈ us, Known key t := by
      have within : ∀ x ∈ indexed ts, Known key x.2 := fun x hx => operands x.2 (List.of_mem_zip hx).2
      generalize indexed ts = rows at within
      induction rows with
      | nil =>
        intro us hus t ht
        rw [List.mem_singleton.mp hus] at ht
        cases ht
      | cons row rows ih =>
        intro us hus t ht
        obtain ⟨x, hx, hus⟩ := List.mem_flatMap.mp hus
        obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hus
        rcases List.mem_cons.mp ht with rfl | ht
        · split at hx
          · rw [List.mem_singleton.mp hx]
            exact hu
          · split at hx
            · rw [List.mem_singleton.mp hx]
              exact within row List.mem_cons_self
            · exact table _ hx
        · exact ih (fun y hy => within y (List.mem_cons_of_mem _ hy)) rest hrest t ht
    have takes (i : Nat) (u : Ty) (hu : Known key u) :
        (((indexed ts).foldr (fun (j, t) rest =>
          (if j == i then [u] else if j == 0 then [t] else ts ++ NumTy.all.map NumTy.ty ++ [Ty.bool]).flatMap
            fun x => rest.map (x :: ·)) [[]]).any fun us => (opRowType ia ctx op targs us).isSome) =
        (((indexed ts).foldr (fun (j, t) rest =>
          (if j == i then [u] else if j == 0 then [t] else ts ++ NumTy.all.map NumTy.ty ++ [Ty.bool]).flatMap
            fun x => rest.map (x :: ·)) [[]]).any fun us => (opRowType ib ctx op targs us).isSome) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor <;> rintro ⟨us, hus, h⟩ <;> refine ⟨us, hus, ?_⟩
      · rw [← R.ops ctx op targs us (asked i u hu us hus)]
        exact h
      · rw [R.ops ctx op targs us (asked i u hu us hus)]
        exact h
    dsimp only
    refine InputInventory.flatMap_congr' fun x hx => ?_
    obtain ⟨i, at_, m⟩ := x
    dsimp only
    cases m with
    | none => rfl
    | some m =>
      cases m with
      | owned => rfl
      | unread => rfl
      | ref k =>
        have first := InputInventory.find?_congr' fun u hu => takes i u (table u hu)
        have mine : WhenSome (KnownMT key) (some (MT.ref k)) := known _ (List.of_mem_zip hx).2
        dsimp only
        rw [first]
        cases k with
        | one t =>
          have hk : Known key t := mine
          simp only [referenceFault, takes i t hk]
        | run => rfl

theorem operandFaultsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {e : ExprW}
    (E : ExprSrc key a cx.sc pt e) : operandFaults (lift a ia cx) pt e = operandFaults cx pt e := by
  cases e with
  | atom x => rfl
  | «infix» op l r site =>
    have hl := exprMTEq R L (AtomSrc.expr (E.atoms l List.mem_cons_self))
    have hr := exprMTEq R L (AtomSrc.expr (E.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [operandFaults, hl, hr, lift_inv, lift_bounds]
    refine rowOperandFaults_eq R _ _ _ _ ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact exprMTKnown R L (AtomSrc.expr (E.atoms l List.mem_cons_self))
    · exact exprMTKnown R L (AtomSrc.expr (E.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)))
  | call c =>
    have args : (c.args.map fun x => (x.2, exprMT (lift a ia cx) pt (.atom x.2))) =
        c.args.map fun x => (x.2, exprMT cx pt (.atom x.2)) :=
      List.map_congr_left fun x hx => by rw [exprMTEq R L (AtomSrc.expr (E.args x hx))]
    simp only [operandFaults, resolveEq R (E.calls c rfl), lift_sc, lift_inv, lift_bounds, (E.calls c rfl).targs, args]
    split
    · split
      · refine rowOperandFaults_eq R _ _ _ _ ?_
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact exprMTKnown R L (AtomSrc.expr (E.args y hy))
      · rfl
    · rfl

theorem scrutineeFault_eq {ib : Inventory} {bounds : List Bound} (A : Agree key ia ib) {e : ExprW} {m : MT} (h : KnownMT key m) :
    scrutineeFault ia bounds e m = scrutineeFault ib bounds e m := by
  unfold scrutineeFault
  rw [selection_eq A h]
  rcases m with u | (u | ⟨p, u⟩) | r
  · rfl
  · have ku : Known key u := h
    simp only [referenceFault, enumOf_eq A ku]
  · rfl
  · rfl

theorem statementFaultsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {i : Nat}
    {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts) :
    statementFaults (lift a ia cx) (some i) s = statementFaults cx (some i) s := by
  have E := (R.stmt hs).expr
  unfold Modules.StmtW.exprs at E
  unfold statementFaults
  cases k : s.kind <;> rw [k] at E
  case ifS e inner other => simp only [exprMTEq R L (E e List.mem_cons_self)]
  case letProp x e => simp only [exprMTEq R L (E e List.mem_cons_self)]
  case matchS e arms =>
    simp only [exprMTEq R L (E e List.mem_cons_self), lift_inv, lift_bounds]
    have known := exprMTKnown R L (E e List.mem_cons_self)
    generalize exprMT cx (some i) e = m at known ⊢
    cases m with
    | none => rfl
    | some m => simp only [Option.bind_some, scrutineeFault_eq R.inv known]
  case ret es =>
    simp only [lift_sc, R.d]
    refine InputInventory.flatMap_congr' fun x hx => ?_
    have mem := paramMem (List.mem_append_right cx.sc.d.header.params (List.of_mem_zip hx).2)
    simp only [exprMTEq R L (E x.1 (List.of_mem_zip hx).1), R.written _ _ _ mem]
  all_goals rfl

theorem offsetLiteralsEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {i : Nat}
    {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts) :
    checkOffsetLiterals (lift a ia cx) (some i) s = checkOffsetLiterals cx (some i) s := by
  unfold checkOffsetLiterals
  first
    | refine bind_left (forIn_congr_mem fun x hx y => ?_)
    | refine forIn_congr_mem fun x hx y => ?_
  simp only [atomEq R L (literalMem hs (List.mem_append_right _ hx))]

theorem referencesEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) {i : Nat}
    {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts) :
    checkReferences (lift a ia cx) (some i) s = checkReferences cx (some i) s := by
  have operands : s.exprs.flatMap (operandFaults (lift a ia cx) (some i)) =
      s.exprs.flatMap (operandFaults cx (some i)) :=
    InputInventory.flatMap_congr' fun e he => operandFaultsEq R L ((R.stmt hs).expr e he)
  simp only [checkReferences, statementFaultsEq R L hs, operands, offsetLiteralsEq R L hs]

/-- A step after the same first run keeps both properties of the walk. -/
theorem stepAfter {f : β → β} {P : β → Prop} {x y : TM α} {k l : α → TM β} (e : x = y)
    (h : ∀ a, k a = post f (l a) ∧ Returns (l a) P) :
    (x >>= k) = post f (y >>= l) ∧ Returns (y >>= l) P := by
  subst e
  exact ⟨sameBind fun a => (h a).1, returnsAfter fun a => (h a).2⟩

set_option maxHeartbeats 8000000 in
theorem bodyEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    bodyTy (lift a ia cx) = post (lift a ia) (bodyTy cx) ∧
      Returns (bodyTy cx) (fun c => c.sc = cx.sc ∧ c.inv = cx.inv ∧ KnownLocals key c.locals) := by
  simp only [bodyTy, lift_sc, R.d]
  refine bodyLoop ⟨rfl, rfl, L⟩ ?_
  rintro ⟨i, s⟩ hmem ⟨c, pending⟩ hy
  obtain ⟨hsc, hinv, hL⟩ := hy
  change c.sc = cx.sc at hsc
  change c.inv = cx.inv at hinv
  change KnownLocals key c.locals at hL
  have R' : Reads key a c.sc ia c.inv := by rw [hsc, hinv]; exact R
  have hmem' : (i, s) ∈ indexed c.sc.d.stmts := by rw [hsc]; exact hmem
  have S := R'.stmt hmem'
  have E := S.expr
  unfold Modules.StmtW.exprs at E
  dsimp only [inLoop]
  refine stepAfter (referencesEq R' hL hmem') fun _ => ?_
  cases k : s.kind <;> rw [k] at E
  case letE x e =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [exprEq R' hL Ee]
      repeat' first | rfl | (apply sameBind; intro m) | split
    · refine returnsBind (exprKnown R' hL Ee) ?_
      rintro (_ | mt) valid
      · exact returnsPure ⟨hsc, hinv, hL⟩
      · exact returnsPure ⟨hsc, hinv, hL.append (KnownLocals.one valid)⟩
  case letProp x e =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [exprEq R' hL Ee]
      repeat' first | rfl | (apply sameBind; intro m) | split
    · refine returnsBind (exprKnown R' hL Ee) ?_
      intro m valid
      split
      · exact returnsPure ⟨hsc, hinv,
          hL.append (KnownLocals.one ((known_named.mp valid).2 _ List.mem_cons_self))⟩
      · exact returnsPure ⟨hsc, hinv, hL⟩
  case letValue x inner => exact ⟨rfl, returnsPure ⟨hsc, hinv, hL⟩⟩
  case letList xs c' =>
    have Ee := E (.call c') List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [binderListEq R' hL Ee]
      apply sameBind
      intro ms
      rfl
    · exact returnsBind (binderListKnown R' hL Ee) fun ms valid =>
        returnsPure ⟨hsc, hinv, hL.append (listed valid)⟩
  case letDestr q bare bs rest src moved =>
    have D := S.destr q bare bs rest src moved k
    refine ⟨?_, ?_⟩
    · simp only [destrEq R' hL D]
      apply sameBind
      intro ls
      rfl
    · exact returnsBind (destrKnown R' hL) fun _ valid => returnsPure ⟨hsc, hinv, hL.append valid⟩
  case assign target e live =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [assignEq R' hL Ee]
      apply sameBind
      intro u
      rfl
    · exact returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL⟩
  case call c' =>
    have Ee := E (.call c') List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [callEq R' hL (Ee.calls c' rfl) Ee.args]
      repeat' first | rfl | (apply sameBind; intro u) | split
    · repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | exact returnsPure ⟨hsc, hinv, hL⟩
        | dsimp only
        | split
  case ret es =>
    refine ⟨?_, returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL⟩⟩
    dsimp only
    rw [postBind]
    refine bind_both (forIn_congr_mem fun e he y => ?_) fun _ => rfl
    simp only [exprEq R' hL (E e he)]
  case give e =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · simp only [exprEq R' hL Ee, lift_locals]
      apply sameBind
      intro m
      split
      · rename_i b0 x xpt xsc heq
        by_cases hn : (c.locals.lookup (x, xpt, .block xsc)).isNone = true
        · simp only [hn, ↓reduceIte]
          all_goals cases m <;> rfl
        · simp only [hn, ↓reduceIte, Bool.false_eq_true]
          all_goals rfl
      · rfl
    · refine returnsBind (exprKnown R' hL Ee) ?_
      rintro (_ | mt) valid
      all_goals repeat' first
        | exact returnsPure ⟨hsc, hinv, hL⟩
        | exact returnsPure ⟨hsc, hinv, hL.append (KnownLocals.one valid)⟩
        | dsimp only
        | split
  case loop label inner => exact ⟨rfl, returnsPure ⟨hsc, hinv, hL⟩⟩
  case forLoop label x lo hi inner =>
    have hlo : AtomSrc c.sc.d (some i) lo :=
      (E (.atom lo) List.mem_cons_self).atoms lo List.mem_cons_self
    have hhi : AtomSrc c.sc.d (some i) hi :=
      (E (.atom hi) (List.mem_cons_of_mem _ List.mem_cons_self)).atoms hi List.mem_cons_self
    refine ⟨?_, returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL.append (KnownLocals.one known_u64)⟩⟩
    dsimp only
    rw [postBind]
    refine bind_both (forIn_congr_mem fun z hz y => ?_) fun _ => rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp only [atomEq R' hL hlo]
    · simp only [atomEq R' hL hhi]
  case brk label =>
    refine ⟨?_, returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL⟩⟩
    simp only [jumpEq R']
    apply sameBind
    intro u
    rfl
  case cont label =>
    refine ⟨?_, returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL⟩⟩
    simp only [jumpEq R']
    apply sameBind
    intro u
    rfl
  case atomicS hs inner =>
    have facts := atomicInputs R' hL (i := i) (scope := s.scope ++ [inner]) (hs := hs)
      fun h mem => E _ (List.mem_map.mpr ⟨h, mem, rfl⟩)
    refine ⟨?_, returnsBind facts.2 fun _ valid => returnsPure ⟨hsc, hinv, hL.append valid⟩⟩
    simp only [facts.1]
    apply sameBind
    intro ls
    rfl
  case guardS e =>
    refine ⟨?_, ?_⟩
    · simp only [exprEq R' hL (E e List.mem_cons_self)]
      repeat' first | rfl | (apply sameBind; intro m) | split
    · repeat' first
        | exact returnsPure ⟨hsc, hinv, hL⟩
        | with_reducible refine returnsAfter (fun _ => ?_)
        | split
  case ifS e inner other =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, returnsAfter fun _ => returnsPure ⟨hsc, hinv, hL⟩⟩
    simp only [exprEq R' hL Ee]
    apply sameBind
    intro u
    rfl
  case matchS e arms =>
    have Ee := E e List.mem_cons_self
    refine ⟨?_, returnsBind (matchKnown R' hL Ee) fun _ valid =>
      returnsPure ⟨hsc, hinv, hL.append valid⟩⟩
    simp only [matchEq R' hL Ee]
    apply sameBind
    intro ls
    rfl

/-! ## The header and the declaration -/

/-- The reports of a header type and the positions they stand at. -/
theorem headerType8Eq (R : Reads key a cx.sc ia cx.inv) {w : TyW} {s : Site} {t : Ty}
    (mem : (none, w, s) ∈ rawItems cx.sc.d) (kt : Known key t) (position : Option String) (root : Nat) :
    headerType8Faults a ia position root s w t =
      headerType8Faults cx.sc cx.inv position root s w t := by
  have shapes : argumentShapes a s w = argumentShapes cx.sc s w := by
    unfold argumentShapes
    exact filterMap_congr_mem fun j _ => by rw [R.suffixes _ _ _ mem j]
  simp only [headerType8Faults, R.d, InputInventory.type8Fault_eq R.inv kt,
    InputInventory.argumentForms_eq R.inv kt, shapes]

set_option maxHeartbeats 2000000 in
theorem headerFaultsEq (R : Reads key a cx.sc ia cx.inv) :
    headerFaults (lift a ia cx) = headerFaults cx := by
  unfold headerFaults
  simp only [lift_sc, lift_inv, R.d]
  refine bind_both (forIn_congr_mem fun x hx y => ?_) fun _ =>
    bind_both (forIn_congr_mem fun x hx y => ?_) fun _ =>
    bind_both (forIn_congr_mem fun x hx y => ?_) fun _ => ?_
  · have mem := paramMem (List.mem_append_left cx.sc.d.header.results (List.of_mem_zip hx).2)
    try dsimp only
    rw [formEq R mem]
    refine bind_congr' (formKnown R mem) fun t kt => ?_
    rcases t with _ | t
    · rfl
    · have kt' : Known key t := kt
      simp only [headerType8Eq R mem kt']
  · have mem := paramMem (List.mem_append_right cx.sc.d.header.params (List.of_mem_zip hx).2)
    try dsimp only
    rw [formEq R mem]
    refine bind_congr' (formKnown R mem) fun t kt => ?_
    rcases t with _ | t
    · rfl
    · have kt' : Known key t := kt
      simp only [headerType8Eq R mem kt']
  · have mem := fieldMem (List.of_mem_zip hx).2
    try dsimp only
    rw [formEq R mem]
    refine bind_congr' (formKnown R mem) fun t kt => ?_
    rcases t with _ | t
    · rfl
    · have kt' : Known key t := kt
      simp only [headerType8Eq R mem kt']
  · first
      | refine forIn_congr_mem fun root hr y => ?_
      | refine bind_left (forIn_congr_mem fun root hr y => ?_)
    try dsimp only
    rw [formEq R (rootMem hr)]

theorem ctxEq {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) :
    TCtx.of a ia = lift a ia (TCtx.of b ib) := by
  simp only [TCtx.of, lift, R.bounds, R.headerLocals]

theorem headerKnownLocals {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) :
    KnownLocals key (headerTy b) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact R.headerKnown p hp

theorem declEq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals) :
    declTy (lift a ia cx) = post (lift a ia) (declTy cx) := by
  have body := bodyEq R L
  unfold declTy
  rw [headerFaultsEq R, body.1, postBind]
  refine bind_right fun _ => ?_
  rw [bindPost, postBind]
  refine bind_congr' body.2 fun last known => ?_
  obtain ⟨hsc, hinv, locals⟩ := known
  have R' : Reads key a last.sc ia last.inv := by rw [hsc, hinv]; exact R
  change (judgeWrites (lift a ia last) >>= fun _ => pure (lift a ia last)) = _
  rw [writesEq R' locals]
  rfl

/-- The restricted typing of a declaration gives the original's state, and
its context with the restricted scope and inventory; the original's final
locals are known. -/
theorem typeDeclEq {b : NameScope} {ib : Inventory} (R : Reads key a b ia ib) :
    typeDeclState a ia = ((typeDeclState b ib).1, lift a ia (typeDeclState b ib).2) ∧
      ((typeDeclState b ib).2.sc = b ∧ (typeDeclState b ib).2.inv = ib ∧
        KnownLocals key (typeDeclState b ib).2.locals) := by
  have hb := bodyEq (cx := TCtx.of b ib) R (headerKnownLocals R)
  refine ⟨?_, hb.2.run ((headerFaults (TCtx.of b ib)).run {}).2⟩
  simp only [typeDeclState, ctxEq R, declEq (cx := TCtx.of b ib) R (headerKnownLocals R)]
  rfl

end Kernel.L3.InputTyping
