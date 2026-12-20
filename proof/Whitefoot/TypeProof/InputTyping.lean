import Whitefoot.TypeProof.InputInventory
import Whitefoot.TypeProof.ScopeTypes

/-! # Typing a declaration from a module's restricted input (#1560)

A declaration is typed twice: in the scope and inventory of its module's
restricted input, and in the original program's. Where the two scopes agree
on the uses the declaration writes and the two inventories agree at the
types the original typing forms, both typings give the same state, and the
restricted context is the original one with its scope and inventory
replaced. `Reads` collects what the two scopes must agree on; every type the
original typing forms has nominals in `key`. -/

namespace Kernel.L3.InputTyping

open TypingState (Returns returnsBind returnsPure returnsAfter returnsYield Next)
open Modules (PlaceW AtomW ExprW CallW StmtW TyW Site Param indexed)
open InputInventory (Known Agree known_named known_run known_unit known_u64 known_param
  element_known fieldOf_eq fieldOf_known isWindow_eq measuresOf_eq judgeMsr1Borrow_eq)
open Scope (WhenSome)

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
  generalize elabTy! sc none x.ty = u at *
  split
  · cases u <;> first | exact h | exact known_run.mp h
  · exact h

theorem KnownMT.subst {m : MT} {σ : List Ty} {ρ : List CArg} (h : KnownMT key m)
    (args : ∀ u ∈ σ, Known key u) : KnownMT key (m.subst σ ρ) := by
  cases m with
  | owned t => exact InputInventory.Known.subst h args
  | ref k => cases k <;> exact InputInventory.Known.subst h args

/-! ## The reads of a declaration's scope -/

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
  constParam : ∀ name, constParamTy a name = constParamTy b name
  constParamKnown : ∀ name, Known key ((constParamTy b name).getD Ty.u64)
  namedConst : ∀ u : NameUse, u.path.single?.isSome = true → ∀ mm nn dv,
    lookup b u = .ok (.target (.decl (.decl mm nn) dv) .namedConst) →
    namedConstTy a mm nn = namedConstTy b mm nn ∧ ∀ t, namedConstTy b mm nn = some t → Known key t
  elab : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → elabTy a pt s w = elabTy b pt s w
  elabKnown : ∀ pt w s, (pt, w, s) ∈ rawItems b.d → ∀ t, elabTy b pt s w = .ok t → Known key t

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
        | exact element_known $A $valid
        | exact known_run.mpr (element_known $A $valid)
        | exact known_run.mpr (known_run.mp $valid)
        | dsimp only [Next, placeOK]
        | split
      · rename_i selected _ _
        exact fieldOf_known $A $valid selected
      · rename_i selected _
        exact fieldOf_known $A $valid selected
    · exact returnsPure $valid))

/-- One step of a place's walk agrees in the two runs at a known
accumulator, and keeps it known. -/
syntax "place_step " term:max : tactic
macro_rules
  | `(tactic| place_step $A) => `(tactic| (
    rintro st _ ⟨⟨mt, root, writable⟩, ok, k⟩ valid
    change KnownMT _ mt at valid
    refine ⟨?_, ?_⟩
    · dsimp only
      repeat' first
        | with_reducible rfl
        | simp only [isWindow_eq $A valid, measuresOf_eq $A valid, fieldOf_eq $A valid,
            ($A).element _ valid]
        | split
    · place_step_known $A valid))

set_option maxHeartbeats 3000000 in
theorem placeKnown {p : PlaceW} {writing : Bool} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    Returns (placeTy cx pt p writing) (WhenSome fun pl => KnownMT key pl.mt) := by
  have A := R.inv
  unfold placeTy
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
  have base : KnownMT key start.mt := by
    split at initial
    · split at initial
      · cases initial
        exact R.constParamKnown _
      · split at initial
        · rename_i lt hlt
          cases initial
          exact L.lookup hlt
        · cases initial
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp initial
      exact (R.namedConst (placeBaseUse p pt) rfl _ _ _ get).2 u hu
    · cases initial
  refine returnsBind (Scope.loop (P := placeOK key) base ?_) ?_
  · rintro step _ ⟨⟨mt, root, writable⟩, ok, k⟩ valid
    change KnownMT key mt at valid
    place_step_known A valid
  · rintro ⟨pl, ok, k⟩ h
    apply returnsPure
    split
    · exact h
    · exact True.intro

set_option maxHeartbeats 3000000 in
theorem placeEq {p : PlaceW} {writing : Bool} (R : Reads key a cx.sc ia cx.inv)
    (L : KnownLocals key cx.locals) :
    placeTy (lift a ia cx) pt p writing = placeTy cx pt p writing := by
  have A := R.inv
  unfold placeTy
  simp only [lift_sc, lift_inv, lift_localTy, R.single (placeBaseUse p pt) rfl, R.constParam,
    noteEq R.std, R.m]
  split
  · rfl
  rename_i found get
  rcases found with l | ⟨t, cls⟩
  · dsimp only
    split
    · dsimp only
      congr 1
      exact loop_congr (P := placeOK key) (R.constParamKnown _) (by place_step A)
    · split
      · rename_i lt hlt
        dsimp only
        congr 1
        exact loop_congr (P := placeOK key) (L.lookup hlt) (by place_step A)
      · rfl
  · rcases t with n | ⟨r, dv⟩ | ⟨r, dv, v⟩ | ⟨n, dom⟩
    · rfl
    · rcases r with ⟨mm, nn⟩ | n
      · cases cls
        case namedConst =>
          dsimp only
          rw [(R.namedConst (placeBaseUse p pt) rfl mm nn dv get).1]
          split
          · rfl
          · rename_i s0 initial
            obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp initial
            dsimp only
            congr 1
            exact loop_congr (P := placeOK key) ((R.namedConst (placeBaseUse p pt) rfl mm nn dv get).2 u hu)
              (by place_step A)
        all_goals rfl
      · rfl
    · rfl
    · rfl

/-! ## Atoms -/

/-- A literal's suffix is among the declaration's written types. -/
def AtomSrc (d : Modules.DeclView) (pt : Point) : AtomW → Prop
  | .lit _ w site => w.isEmpty = false → (pt, w, site) ∈ rawItems d
  | _ => True

theorem suffixKnown {w : TyW} {s : Site} (R : Reads key a cx.sc ia cx.inv)
    (mem : (pt, w, s) ∈ rawItems cx.sc.d) :
    Returns (cx.elab pt s w) (WhenSome (Known key)) := by
  unfold TCtx.elab
  split
  · exact returnsPure (R.elabKnown _ _ _ mem _ (by assumption))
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
        | exact known_param
        | assumption
        | dsimp only [WhenSome, KnownMT] at *
        | split
  | read p | move p | borrow p =>
    rw [atomTy]
    all_goals repeat' first
      | with_reducible refine returnsBind (placeKnown R L) (fun pl good => ?_)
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
  have A := R.inv
  cases x with
  | lit text suffix site =>
    simp only [atomTy, TCtx.elab, lift_sc, lift_bounds]
    split
    · rfl
    · rename_i hne
      rw [R.elab _ _ _ (src (by simpa using hne))]
  | read p => simp only [atomTy, placeEq R L]
  | move p => simp only [atomTy, placeEq R L]
  | borrow p =>
    have known : ∀ (q : PlaceW) t r w,
        (Id.run ((placeTy cx pt q false).run {})).1 = some ⟨.owned t, r, w⟩ → Known key t := by
      intro q t r w h
      have k := (placeKnown (p := q) (writing := false) R L).run {}
      change ((placeTy cx pt q false).run {}).1 = _ at h
      rw [h] at k
      exact k
    simp only [atomTy, placeEq R L, lift_inv]
    repeat' first
      | with_reducible rfl
      | rw [judgeMsr1Borrow_eq A (known _ _ _ _ ‹_›)]
      | split

end Kernel.L3.InputTyping
