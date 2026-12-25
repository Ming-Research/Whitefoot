import Whitefoot.TypeProof.InputQuestionInventory
import Whitefoot.TypeProof.InputTyping

/-! # TYPE-9's questions on a module's restricted input (#1662)

A declaration's question list reads its typing context: the header's and the
fields' types, the exchanges its written types name, and at each statement
the types of its atoms, expressions and calls, the resolved callee's result
templates and the written type arguments. `questions_eq` gives the same list
for the restricted context and the original one, given `Reads`, which typing
needs, and `PlaceReads`, what the questions read beyond it. `questions_known`
says that every type a question places names only nominals in `key`. -/

namespace Kernel.L3.InputTyping

open Modules (AtomW ExprW CallW StmtW StmtKind Site indexed)
open ModuleTables (Known known_named known_param)
open InputInventory (Agree findSome?_congr' fieldOf_known placeStep_known partQuestions_eq resultSite_eq
  bindingTemplates_eq supplyingArgument_eq)
open _root_.Kernel.L3.Scope (WhenSome)

variable {key : DeclId → Prop} {a : NameScope} {ia : Inventory} {cx : TCtx}

/-- What the questions of a declaration read of its two scopes beyond
`Reads`: the results' types, the fields' types, the raw exchanges and the
types of each written call's type arguments. -/
structure PlaceReads (key : DeclId → Prop) (a b : NameScope) : Prop where
  header : ∀ x ∈ b.d.header.params ++ b.d.header.results, paramMT a x = paramMT b x
  headerKnown : ∀ x ∈ b.d.header.params ++ b.d.header.results, KnownMT key (paramMT b x)
  fields : ∀ f ∈ b.d.fields, elabTy! a none f.ty = elabTy! b none f.ty
  fieldsKnown : ∀ f ∈ b.d.fields, Known key (elabTy! b none f.ty)
  raw : rawExchanges a id = rawExchanges b id
  rawKnown : ∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges b id →
    ∀ u, q.placed = .value u → Known key u
  sites : ∀ i c, (i, c) ∈ b.d.writtenCalls → ∀ x y : TCtx, x.sc = a → y.sc = b →
    callTypeSites x i c id = callTypeSites y i c id ∧
      ∀ z ∈ callTypeSites y i c id, Known key z.1

/-! ## Known types of the values read -/

theorem ownedTy_known {m : MT} {t : Ty} (h : KnownMT key m) (e : m.ownedTy? = some t) :
    Known key t := by
  cases m with
  | owned u =>
    cases e
    exact h
  | ref k => cases e
  | unread _ => cases e

theorem ownedType_known {m : Option MT} (h : WhenSome (KnownMT key) m) :
    ∀ t ∈ ownedTypeOf m, Known key t := by
  intro t ht
  cases m with
  | none => simp [ownedTypeOf] at ht
  | some m =>
    cases m with
    | owned v =>
      simp only [ownedTypeOf, List.mem_singleton] at ht
      subst ht
      exact h
    | ref k => simp [ownedTypeOf] at ht
    | unread _ => simp [ownedTypeOf] at ht

theorem ownedResults_known {rs : Option (List MT)} (h : WhenSome (Results key) rs) :
    ∀ t ∈ ownedResultTypes rs, Known key t := by
  intro t ht
  cases rs with
  | none => simp [ownedResultTypes] at ht
  | some ms =>
    obtain ⟨m, hm, e⟩ := List.mem_filterMap.mp ht
    exact ownedTy_known (h m hm) e

theorem hasKnown {m : MT} (h : KnownMT key m) : Scope.Has (Known key) m := by
  cases m with
  | owned t => exact h
  | ref k => cases k <;> exact h
  | unread _ => trivial

theorem whenHas {m : Option MT} (h : WhenSome (KnownMT key) m) :
    WhenSome (Scope.Has (Known key)) m := by
  cases m with
  | none => exact True.intro
  | some m => exact hasKnown h

theorem written_call {d : Modules.DeclView} {i : Nat} {s : StmtW} {c : CallW}
    (hs : (i, s) ∈ indexed d.stmts) (hc : ExprW.call c ∈ s.exprs) : (i, c) ∈ d.writtenCalls :=
  List.mem_flatMap.mpr ⟨(i, s), hs, List.mem_map.mpr ⟨c, (TypingState.call_iff s c).mpr hc, rfl⟩⟩

/-! ## Result templates -/

theorem ownInstance_known {id : DeclId} (h : key id) (decl : Decl) :
    Known key (ownInstance id decl) := by
  refine known_named.mpr ⟨h, fun u hu => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
  exact known_param k

theorem results_eq {sa sb : NameScope} {xs : List Modules.Param}
    (h : ∀ x ∈ xs, paramMT sa x = paramMT sb x) :
    (xs.filterMap fun x => (paramMT sa x).ownedTy?) = xs.filterMap fun x => (paramMT sb x).ownedTy? :=
  EntryChange.filterMap_agree fun x hx => by rw [h x hx]

theorem results_known {sb : NameScope} {xs : List Modules.Param}
    (h : ∀ x ∈ xs, KnownMT key (paramMT sb x)) :
    ∀ t ∈ (xs.filterMap fun x => (paramMT sb x).ownedTy?), Known key t := by
  intro t ht
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp ht
  exact ownedTy_known (h x hx) e

theorem resultTemplates_eq (R : Reads key a cx.sc ia cx.inv) {callee : Option CalleeIs}
    (ok : CalleeOK key a cx.sc callee) :
    resultTemplates (lift a ia cx) callee = resultTemplates cx callee := by
  cases callee with
  | none => rfl
  | some k =>
    cases k with
    | construct id v => simp only [resultTemplates, lift_inv, R.inv.find id ok.1]
    | source m f d =>
      have S : SigReads key (NameScope.of cx.sc.pr cx.sc.l3 a.p m f d)
        (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d := ok
      simp only [resultTemplates, lift_sc, R.pr, R.l3]
      exact results_eq fun x hx => S.sig x (List.mem_append_right _ hx)
    | prelude n => rfl
    | member r iface name =>
      have M : MemberReads key a cx.sc r iface := ok
      simp only [resultTemplates, lift_sc]
      cases hb : scopeOf cx.sc r iface with
      | none => rw [M.miss hb]
      | some isb =>
        obtain ⟨isa, ha, same⟩ := M.hit isb hb
        rw [ha]
        cases hf : iface.members.find? (·.name == name) with
        | none => rfl
        | some mem =>
          exact results_eq fun x hx =>
            same mem (List.mem_of_find?_eq_some hf) x (List.mem_append_right _ hx)
    | _ => rfl

theorem resultTemplates_known (R : Reads key a cx.sc ia cx.inv) {callee : Option CalleeIs}
    (ok : CalleeOK key a cx.sc callee) : ∀ t ∈ resultTemplates cx callee, Known key t := by
  cases callee with
  | none => exact fun _ h => nomatch h
  | some k =>
    cases k with
    | construct id v =>
      intro t ht
      have ht' : t ∈ ((cx.inv.find? id).map (ownInstance id)).toList := ht
      obtain ⟨decl, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ht')
      exact ownInstance_known ok.1 decl
    | source m f d =>
      have S : SigReads key (NameScope.of cx.sc.pr cx.sc.l3 a.p m f d)
        (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d) d := ok
      exact results_known S.known
    | prelude n =>
      simp only [resultTemplates, Prelude.signature]
      cases hf : Prelude.function? n with
      | none => exact fun _ h => nomatch h
      | some f => exact results_known (R.preludeKnown n f hf)
    | member r iface name =>
      have M : MemberReads key a cx.sc r iface := ok
      simp only [resultTemplates]
      cases hb : scopeOf cx.sc r iface with
      | none => exact fun _ h => nomatch h
      | some isb =>
        cases hf : iface.members.find? (·.name == name) with
        | none => exact fun _ h => nomatch h
        | some mem => exact results_known (M.known isb hb mem (List.mem_of_find?_eq_some hf))
    | _ => exact fun _ h => nomatch h

theorem bindingTemplates_known (A : Agree key ia cx.inv) (kind : StmtKind) {results : List Ty}
    (hr : ∀ t ∈ results, Known key t) (count : Nat) :
    ∀ t ∈ bindingTemplates cx.inv kind results count, Known key t := by
  intro t ht
  unfold bindingTemplates at ht
  split at ht
  · rw [List.eq_of_mem_replicate ht]
    exact known_param _
  · have hk := hr _ List.mem_cons_self
    split at ht
    · cases ht
    · obtain ⟨arm, _, ht⟩ := List.mem_flatMap.mp ht
      split at ht
      · split at ht
        · cases ht
        · obtain ⟨⟨field, x⟩, _, e⟩ := List.mem_filterMap.mp ht
          try dsimp only at e
          split at e
          · cases e
          · cases e
          · rename_i hf
            exact ownedTy_known (fieldMode_known (fieldOf_known A hk hf)) e
      · cases ht
  · obtain rfl := List.mem_singleton.mp ht
    exact (known_named.mp (hr _ List.mem_cons_self)).2 _ List.mem_cons_self
  · exact hr t ht

/-! ## Bindings -/

/-- The argument that supplies a binding's refusal, when it has a site of
its own. -/
def supplySite (inv : Inventory) (args : List (Ty × Site)) (site : Site) (placed : Placed)
    (part : Option Ty) : Option Site := do
  let .value u := placed | none
  let part ← part
  let s ← supplyingArgument inv (placeSummaries inv) args part u .binding
  guard (s != site)
  return s

/-- `bindingSites` at a statement whose value is the call `c`. -/
def callBindings (y : TCtx) (i : Nat) (kind : StmtKind) (c : CallW)
    (bindings : List LocatedQuestion) : List LocatedQuestion :=
  let callee := (Id.run ((resolveCallee y (some i) c).run {})).1
  let templates := bindingTemplates y.inv kind (resultTemplates y callee) bindings.length
  let args := callTypeSites y i c id
  (indexed bindings).map fun (k, q, site) =>
    match supplySite y.inv args c.site q.placed templates[k]? with
    | some s => ({ q with at_ := .targ }, s)
    | none => (q, site)

theorem supplySite_eq (A : Agree key ia cx.inv) {args : List (Ty × Site)}
    (hargs : ∀ x ∈ args, Known key x.1) (site : Site) {placed : Placed} {part : Option Ty}
    (hu : ∀ u, placed = .value u → Known key u) (hp : ∀ t, part = some t → Known key t) :
    supplySite ia args site placed part = supplySite cx.inv args site placed part := by
  cases placed with
  | reference r => rfl
  | value u =>
    cases part with
    | none => simp only [supplySite, Option.bind_eq_bind, Option.bind_none]
    | some t =>
      simp only [supplySite, Option.bind_eq_bind, Option.bind_some,
        supplyingArgument_eq A hargs (hp t rfl) (hu u rfl) .binding]

theorem callee_ok (R : Reads key a cx.sc ia cx.inv) {i : Nat} {c : CallW}
    (hc : (i, c) ∈ cx.sc.d.writtenCalls) :
    CalleeOK key a cx.sc (Id.run ((resolveCallee cx (some i) c).run {})).1 :=
  (resolveOK (R.calls i c hc)).run {}

theorem callBindings_eq (R : Reads key a cx.sc ia cx.inv) (Q : PlaceReads key a cx.sc)
    {i : Nat} {c : CallW} (hc : (i, c) ∈ cx.sc.d.writtenCalls) (kind : StmtKind)
    {qs : List LocatedQuestion} (hq : ∀ x ∈ qs, ∀ u, x.1.placed = .value u → Known key u) :
    callBindings (lift a ia cx) i kind c qs = callBindings cx i kind c qs := by
  have ok := callee_ok R hc
  obtain ⟨se, sk⟩ := Q.sites i c hc (lift a ia cx) cx rfl rfl
  simp only [callBindings, resolveEq R (R.calls i c hc), se, lift_inv]
  generalize (Id.run ((resolveCallee cx (some i) c).run {})).1 = callee at ok ⊢
  have tk := resultTemplates_known R ok
  simp only [resultTemplates_eq R ok, bindingTemplates_eq R.inv kind tk]
  have bk := bindingTemplates_known R.inv kind tk qs.length
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨k, q, site⟩ := x
  dsimp only
  rw [supplySite_eq R.inv sk c.site (hq (q, site) (BindingProjection.mem_of_indexed hx))
    fun t e => bk t (List.mem_of_getElem? e)]

theorem bindingSites_eq (R : Reads key a cx.sc ia cx.inv) (Q : PlaceReads key a cx.sc)
    {i : Nat} {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts) {qs : List LocatedQuestion}
    (hq : ∀ x ∈ qs, ∀ u, x.1.placed = .value u → Known key u) :
    bindingSites (lift a ia cx) (placeSummaries (lift a ia cx).inv) i s.kind id qs =
      bindingSites cx (placeSummaries cx.inv) i s.kind id qs := by
  have tail : ∀ (kind : StmtKind) (c : CallW),
      (∀ y : TCtx, bindingSites y (placeSummaries y.inv) i kind id qs =
        if qs.isEmpty || y.sc.d.argumentSites.isEmpty then qs else callBindings y i kind c qs) →
      ExprW.call c ∈ s.exprs →
      bindingSites (lift a ia cx) (placeSummaries (lift a ia cx).inv) i kind id qs =
        bindingSites cx (placeSummaries cx.inv) i kind id qs := by
    intro kind c form hc
    rw [form, form, callBindings_eq R Q (written_call hs hc) kind hq, lift_sc, R.d]
  have plain : ∀ (kind : StmtKind), (∀ y : TCtx, bindingSites y (placeSummaries y.inv) i kind id qs = qs) →
      bindingSites (lift a ia cx) (placeSummaries (lift a ia cx).inv) i kind id qs =
        bindingSites cx (placeSummaries cx.inv) i kind id qs := by
    intro kind form
    rw [form, form]
  cases hk : s.kind with
  | letE x e =>
    cases e with
    | call c => exact tail _ c (fun _ => rfl) (by simp [Modules.StmtW.exprs, hk])
    | _ => exact plain _ fun y => by unfold bindingSites; split <;> rfl
  | letProp x e =>
    cases e with
    | call c => exact tail _ c (fun _ => rfl) (by simp [Modules.StmtW.exprs, hk])
    | _ => exact plain _ fun y => by unfold bindingSites; split <;> rfl
  | give e =>
    cases e with
    | call c => exact tail _ c (fun _ => rfl) (by simp [Modules.StmtW.exprs, hk])
    | _ => exact plain _ fun y => by unfold bindingSites; split <;> rfl
  | matchS e arms =>
    cases e with
    | call c => exact tail _ c (fun _ => rfl) (by simp [Modules.StmtW.exprs, hk])
    | _ => exact plain _ fun y => by unfold bindingSites; split <;> rfl
  | letList xs c => exact tail _ c (fun _ => rfl) (by simp [Modules.StmtW.exprs, hk])
  | _ => exact plain _ fun y => by unfold bindingSites; split <;> rfl

/-! ## Intermediate values -/

/-- The questions of an operand that goes to `dest`. -/
def operandPlaces (y : TCtx) (i : Nat) (dest : ValuePlace) (x : AtomW) : List LocatedQuestion :=
  let ts := ownedTypeOf (Id.run ((atomTy y (some i) x).run {})).1
  match x with
  | .move p => ts.map fun t => (moveQuestion (id t) dest, p.site)
  | _ => ts.flatMap fun t => partQuestions y.inv (id t) fun _ _ _ => (.type, x.site)

/-- The questions of the values a call takes and gives. -/
def callPlaces (y : TCtx) (i : Nat) (c : CallW) : List LocatedQuestion :=
  let callee := (Id.run ((resolveCallee y (some i) c).run {})).1
  let dest := match callee with
    | some (.construct _ none) => ValuePlace.field
    | some (.construct _ (some _)) => .payloadField
    | _ => .valueParam
  let exchange : List LocatedQuestion :=
    match callee with
    | some (.prelude n) =>
      if !y.sc.l3.exchange n then [] else
      (exchangeOperand y i c).toList.map fun t =>
        (⟨.value (id t), .exchangeOperand, .call⟩, c.site)
    | _ => []
  let ts := ownedResultTypes (Id.run ((callTy y (some i) c).run {})).1.1
  let templates := resultTemplates y callee
  let args := callTypeSites y i c id
  exchange ++ (ExprW.call c).atoms.flatMap (operandPlaces y i dest) ++
    (indexed ts).flatMap fun (k, t) =>
      partQuestions y.inv (id t) (resultSite y.inv (placeSummaries y.inv) c.site args templates[k]?)

/-- The questions of the values an expression evaluates. -/
def exprPlaces (y : TCtx) (i : Nat) (dest : ValuePlace) : ExprW → List LocatedQuestion
  | .atom x => operandPlaces y i dest x
  | .infix op l r site =>
    operandPlaces y i .valueParam l ++ operandPlaces y i .valueParam r ++
      (ownedTypeOf (Id.run ((exprTy y (some i) (.infix op l r site)).run {})).1).flatMap fun t =>
        partQuestions y.inv (id t) fun _ _ _ => (.call, site)
  | .call c => callPlaces y i c

theorem partQuestions_locate {inv : Inventory} {t : Ty}
    {l1 l2 : Nat → Ty → ValuePlace → Type9At × Site}
    (h : ∀ j u s, (u, s) ∈ placeStepTys inv t → l1 j u s = l2 j u s) :
    partQuestions inv t l1 = partQuestions inv t l2 := by
  unfold partQuestions
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨j, u, s⟩ := x
  dsimp only
  rw [h j u s (BindingProjection.mem_of_indexed hx)]

theorem operandPlaces_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {x : AtomW} (src : AtomSrc cx.sc.d (some i) x) (dest : ValuePlace) :
    operandPlaces (lift a ia cx) i dest x = operandPlaces cx i dest x := by
  have kn : WhenSome (KnownMT key) (Id.run ((atomTy cx (some i) x).run {})).1 :=
    (atomKnown R L src).run {}
  have parts : ((ownedTypeOf (Id.run ((atomTy cx (some i) x).run {})).1).flatMap fun t =>
        partQuestions ia (id t) fun _ _ _ => (.type, x.site)) =
      (ownedTypeOf (Id.run ((atomTy cx (some i) x).run {})).1).flatMap fun t =>
        partQuestions cx.inv (id t) fun _ _ _ => (.type, x.site) :=
    EntryChange.flatMap_agree fun t ht => partQuestions_eq R.inv (ownedType_known kn t ht) _
  unfold operandPlaces
  simp only [atomEq R L src, lift_inv]
  cases x <;> first | rfl | exact parts

theorem exchangeOperand_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    {i : Nat} {c : CallW} (src : ∀ x ∈ c.args, AtomSrc cx.sc.d (some i) x.2) :
    exchangeOperand (lift a ia cx) i c = exchangeOperand cx i c := by
  unfold exchangeOperand
  refine findSome?_congr' fun x hx => ?_
  obtain ⟨n, x⟩ := x
  simp only [atomEq R L (src (n, x) hx)]

theorem callPlaces_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (Q : PlaceReads key a cx.sc) {i : Nat} {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts)
    {c : CallW} (he : ExprW.call c ∈ s.exprs) :
    callPlaces (lift a ia cx) i c = callPlaces cx i c := by
  have hc := written_call hs he
  have E := (R.stmt hs).expr _ he
  have C := R.calls i c hc
  have ok := callee_ok R hc
  obtain ⟨se, sk⟩ := Q.sites i c hc (lift a ia cx) cx rfl rfl
  have rk : WhenSome (Results key) (Id.run ((callTy cx (some i) c).run {})).1.1 :=
    (callKnown R L C E.args).run {}
  have ops : ∀ dest, (ExprW.call c).atoms.flatMap (operandPlaces (lift a ia cx) i dest) =
      (ExprW.call c).atoms.flatMap (operandPlaces cx i dest) := fun dest =>
    EntryChange.flatMap_agree fun x hx => operandPlaces_eq R L (E.atoms x hx) dest
  simp only [callPlaces, resolveEq R C, callEq R L C E.args, exchangeOperand_eq R L E.args, ops, se,
    lift_inv, lift_sc, R.l3]
  generalize (Id.run ((resolveCallee cx (some i) c).run {})).1 = callee at ok ⊢
  have tk := resultTemplates_known R ok
  simp only [resultTemplates_eq R ok]
  refine EntryChange.append_agree rfl (EntryChange.flatMap_agree fun x hx => ?_)
  obtain ⟨k, t⟩ := x
  have kt : Known key t := ownedResults_known rk t (BindingProjection.mem_of_indexed hx)
  dsimp only
  refine (partQuestions_eq R.inv kt _).trans (partQuestions_locate fun j u v hu => ?_)
  exact resultSite_eq R.inv sk c.site (fun t' e => tk t' (List.mem_of_getElem? e)) j
    (placeStep_known R.inv kt hu) v

theorem exprPlaces_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (Q : PlaceReads key a cx.sc) {i : Nat} {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts)
    {e : ExprW} (he : e ∈ s.exprs) (dest : ValuePlace) :
    exprPlaces (lift a ia cx) i dest e = exprPlaces cx i dest e := by
  have E := (R.stmt hs).expr e he
  cases e with
  | atom x => exact operandPlaces_eq R L (E.atoms x List.mem_cons_self) dest
  | «infix» op l r site =>
    have kn : WhenSome (KnownMT key)
        (Id.run ((exprTy cx (some i) (.infix op l r site)).run {})).1 := (exprKnown R L E).run {}
    have parts : ((ownedTypeOf (Id.run ((exprTy cx (some i) (.infix op l r site)).run {})).1).flatMap
          fun t => partQuestions ia (id t) fun _ _ _ => (.call, site)) =
        (ownedTypeOf (Id.run ((exprTy cx (some i) (.infix op l r site)).run {})).1).flatMap
          fun t => partQuestions cx.inv (id t) fun _ _ _ => (.call, site) :=
      EntryChange.flatMap_agree fun t ht => partQuestions_eq R.inv (ownedType_known kn t ht) _
    simp only [exprPlaces, operandPlaces_eq R L (E.atoms l List.mem_cons_self),
      operandPlaces_eq R L (E.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)), exprEq R L E,
      lift_inv, parts]
  | call c => exact callPlaces_eq R L Q hs he

theorem intermediateQuestions_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (Q : PlaceReads key a cx.sc) {i : Nat} {s : StmtW} (hs : (i, s) ∈ indexed cx.sc.d.stmts) :
    intermediateQuestions (lift a ia cx) (placeSummaries (lift a ia cx).inv) i s id =
      intermediateQuestions cx (placeSummaries cx.inv) i s id := by
  have same : s.exprs.flatMap (exprPlaces (lift a ia cx) i (moveDestination s.kind)) =
      s.exprs.flatMap (exprPlaces cx i (moveDestination s.kind)) :=
    EntryChange.flatMap_agree fun e he => exprPlaces_eq R L Q hs he _
  have form : ∀ y : TCtx, intermediateQuestions y (placeSummaries y.inv) i s id = match s.kind with
      | .letDestr _ _ _ _ p true => operandPlaces y i .binding (.move p)
      | _ => s.exprs.flatMap (exprPlaces y i (moveDestination s.kind)) := by
    intro y
    unfold intermediateQuestions
    cases s.kind with
    | letDestr q bare bs rest p moved =>
      cases moved with
      | true => rfl
      | false => exact EntryChange.flatMap_agree fun e _ => by cases e <;> rfl
    | _ => exact EntryChange.flatMap_agree fun e _ => by cases e <;> rfl
  rw [form, form, same]
  split
  · exact operandPlaces_eq (x := .move _) R L True.intro .binding
  · rfl

/-! ## The whole list -/

/-- A value of a type that is not a run takes `place`. -/
def askAt (t : Ty) (place : ValuePlace) (site : Site) : List LocatedQuestion :=
  match t with
  | .run .. => []
  | _ => [(⟨.value (id t), place, .type⟩, site)]

theorem askAt_known {t : Ty} (h : Known key t) {place : ValuePlace} {site : Site} :
    ∀ x ∈ askAt t place site, ∀ u, x.1.placed = .value u → Known key u := by
  intro x hx u eq
  unfold askAt at hx
  split at hx
  · cases hx
  · obtain rfl := List.mem_singleton.mp hx
    cases eq
    exact h

/-- The values statement `i` binds. -/
def boundPlaces (y : TCtx) (i : Nat) (kind : StmtKind) : List LocatedQuestion :=
  match kind with
  | .letValue .. | .letE _ (.atom (.move _)) | .give (.atom (.move _)) => []
  | .give e =>
    (ownedTypeOf (Id.run ((exprTy y (some i) e).run {})).1).flatMap fun t =>
      askAt t .binding y.sc.d.site
  | _ => y.locals.flatMap fun ((_, pt, _), lt) =>
    if pt != some i then [] else
    match lt.mt with
    | .owned t => askAt t .binding y.sc.d.site
    | _ => []

theorem boundPlaces_eq (d : a.d = cx.sc.d) {i : Nat} {kind : StmtKind}
    (gives : ∀ e, kind = .give e →
      exprTy (lift a ia cx) (some i) e = exprTy cx (some i) e) :
    boundPlaces (lift a ia cx) i kind = boundPlaces cx i kind := by
  cases kind with
  | give e =>
    have same := gives e rfl
    cases e with
    | atom x => cases x <;> simp only [boundPlaces, lift_sc, d, same]
    | _ => simp only [boundPlaces, lift_sc, d, same]
  | letE x e =>
    cases e with
    | atom x => cases x <;> simp only [boundPlaces, lift_sc, lift_locals, d]
    | _ => simp only [boundPlaces, lift_sc, lift_locals, d]
  | _ => simp only [boundPlaces, lift_sc, lift_locals, d]

theorem boundPlaces_known (L : KnownLocals key cx.locals) {i : Nat} {kind : StmtKind}
    (gives : ∀ e, kind = .give e →
      WhenSome (KnownMT key) (Id.run ((exprTy cx (some i) e).run {})).1) :
    ∀ x ∈ boundPlaces cx i kind, ∀ u, x.1.placed = .value u → Known key u := by
  have locals : ∀ x ∈ (cx.locals.flatMap fun ((_, pt, _), lt) =>
      if pt != some i then [] else
      match lt.mt with
      | .owned t => askAt t .binding cx.sc.d.site
      | _ => []), ∀ u, x.1.placed = .value u → Known key u := by
    intro x hx u eq
    obtain ⟨⟨⟨n, pt, k⟩, lt⟩, hl, hx⟩ := List.mem_flatMap.mp hx
    have kn : KnownMT key lt.mt := L _ hl
    dsimp only at hx
    split at hx
    · cases hx
    · generalize lt.mt = m at kn hx
      cases m with
      | owned t => exact askAt_known (t := t) kn x hx u eq
      | ref k => cases hx
      | unread _ => cases hx
  intro x hx u eq
  unfold boundPlaces at hx
  split at hx
  · cases hx
  · cases hx
  · cases hx
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact askAt_known (ownedType_known (gives _ (by first | rfl | assumption)) t ht) x hx u eq
  · exact locals x hx u eq

/-- The values a declaration's fields and signature hold. -/
def headerPlaces (y : TCtx) : List LocatedQuestion :=
  (y.sc.d.fields.flatMap fun f =>
    match elabTy! y.sc none f.ty with
    | .run .. => []
    | t =>
      let s := if f.payload then ValuePlace.payloadField else .field
      [((⟨.value t, s, .type⟩, f.site) : LocatedQuestion)]) ++
  (indexed (y.sc.d.header.params ++ y.sc.d.header.results)).flatMap fun (j, x) =>
    match paramMT y.sc x with
    | .owned t =>
      askAt t (if j < y.sc.d.header.params.length then ValuePlace.valueParam else .result)
        (y.sc.d.sitesAt j 0 y.sc.d.site).argument
    | _ => []

theorem headerPlaces_eq (d : a.d = cx.sc.d) (Q : PlaceReads key a cx.sc) :
    headerPlaces (lift a ia cx) = headerPlaces cx := by
  simp only [headerPlaces, lift_sc, d]
  refine EntryChange.append_agree (EntryChange.flatMap_agree fun f hf => ?_) (EntryChange.flatMap_agree fun x hx => ?_)
  · rw [Q.fields f hf]
  · obtain ⟨j, x⟩ := x
    dsimp only
    rw [Q.header x (BindingProjection.mem_of_indexed hx)]

/-- The raw exchanges written at `pt`. -/
def rawPlaces (sc : NameScope) (pt : Point) : List (Option Nat × LocatedQuestion) :=
  (rawExchanges sc id).filterMap fun (p, q) => if pt == p then some q else none

theorem questions_form (y : TCtx) :
    type9Questions y.sc y = headerQuestions (headerPlaces y) (rawPlaces y.sc none) [] ++
      (indexed y.sc.d.stmts).flatMap fun (i, s) =>
        inSourceOrder (bindingSites y (placeSummaries y.inv) i s.kind id (boundPlaces y i s.kind) ++
          (rawPlaces y.sc (some i)).map Prod.snd ++ intermediateQuestions y (placeSummaries y.inv) i s id) :=
  rfl

/-- The restricted context asks the questions the original one asks. -/
theorem questions_eq (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (Q : PlaceReads key a cx.sc) :
    type9Questions a (lift a ia cx) = type9Questions cx.sc cx := by
  have form := questions_form (lift a ia cx)
  rw [lift_sc] at form
  rw [form, questions_form cx, headerPlaces_eq R.d Q, R.d]
  simp only [rawPlaces, Q.raw]
  refine EntryChange.append_agree rfl (EntryChange.flatMap_agree fun x hx => ?_)
  obtain ⟨i, s⟩ := x
  have gives : ∀ e, s.kind = .give e → e ∈ s.exprs := fun e k => by simp [Modules.StmtW.exprs, k]
  have known := boundPlaces_known L (i := i) (kind := s.kind) fun e k =>
    (exprKnown R L ((R.stmt hx).expr e (gives e k))).run {}
  dsimp only
  rw [boundPlaces_eq R.d fun e k => exprEq R L ((R.stmt hx).expr e (gives e k)),
    bindingSites_eq R Q hx known, intermediateQuestions_eq R L Q hx]

/-- Every type a question of the original context places is known. -/
theorem questions_known (R : Reads key a cx.sc ia cx.inv) (L : KnownLocals key cx.locals)
    (Q : PlaceReads key a cx.sc) :
    ∀ x ∈ type9Questions cx.sc cx, ∀ u, x.1.placed = .value u → Known key u :=
  Scope.questionsIn (P := Known key) (cx := cx) {
    parts := fun h hu => placeStep_known R.inv h hu
    header := fun x hx => hasKnown (Q.headerKnown x hx)
    locals := fun x hx => hasKnown (L x hx)
    fields := Q.fieldsKnown
    raw := Q.rawKnown
    atoms := fun _ _ hs e he x hx => whenHas ((atomKnown R L (((R.stmt hs).expr e he).atoms x hx)).run {})
    exprs := fun _ _ hs e he => whenHas ((exprKnown R L ((R.stmt hs).expr e he)).run {})
    calls := fun i _ hs c hc => by
      have rk : WhenSome (Results key) (Id.run ((callTy cx (some i) c).run {})).1.1 :=
        (callKnown R L (R.calls i c (written_call hs hc)) ((R.stmt hs).expr _ hc).args).run {}
      revert rk
      generalize (Id.run ((callTy cx (some i) c).run {})).1.1 = rs
      intro rk
      cases rs with
      | none => exact True.intro
      | some ms => exact fun m hm => hasKnown (rk m hm)
    destr := fun _ _ _ _ _ _ _ _ _ => whenHas ((atomKnown (x := .move _) R L True.intro).run {}) }

end Kernel.L3.InputTyping

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.L3.InputTyping.append_congr :
    type_of% @Kernel.EntryChange.append_agree := @Kernel.EntryChange.append_agree
