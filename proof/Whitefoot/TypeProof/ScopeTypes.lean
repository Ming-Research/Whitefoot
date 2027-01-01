module

import all Init.Data.Repr
public import Whitefoot.TypeProof.ArgumentStream
public import Whitefoot.TypeProof.ArgumentTraces
public import Whitefoot.TypeProof.Typing
public import Whitefoot.TypeProof.TypingPrefix
public import Whitefoot.TypeProof.PartTypes
public import Whitefoot.TypeProof.ArgumentColumns
public import Whitefoot.TypeProof.ElaboratedShapes
public import Whitefoot.TypeProof.Generated
public import Whitefoot.TypeProof.SelectedCalls
public import Whitefoot.TypeProof.RootRows
public import Whitefoot.StatementsL3

/-! # The types in a declaration's scope (piece 11, part 5) -/

@[expose] public section


namespace Kernel.L3

variable {inv : Inventory} {ctx : List Bound} {nc : Nat} {t : Ty}

theorem ArgumentType.unit : ArgumentType inv ctx nc .unit := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs]

theorem ArgumentType.u64 : ArgumentType inv ctx nc Ty.u64 := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.u64, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs] <;> rfl

theorem ArgumentType.param {k : Nat} (hk : k < ctx.length) : ArgumentType inv ctx nc (.param k) := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, hk]

/-- The domain of a function argument: each type inside it is applied and
every parameter it names is one of the scope's. -/
def FnType (inv : Inventory) (ctx : List Bound) (nc : Nat) (g : FnTy) : Prop :=
  AppliedFn inv g ∧ ScopedFn ctx.length nc g

theorem ArgumentType.named {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (arity : Arity inv id ts cs fs) (args : ∀ u ∈ ts, ArgumentType inv ctx nc u)
    (consts : ∀ a ∈ cs, ConstScoped nc a) (fns : ∀ g ∈ fs, FnType inv ctx nc g) :
    ArgumentType inv ctx nc (.named id ts cs fs) :=
  ⟨applied_named.mpr ⟨arity, fun u hu => (args u hu).1, fun g hg => (fns g hg).1⟩,
    scoped_named.mpr ⟨fun u hu => (args u hu).2, consts, fun g hg => (fns g hg).2⟩⟩

mutual
/-- A function argument is in the domain when each type and const inside it is. -/
theorem fnType_of (a : Argument)
    (types : ∀ b, Subterm a b → ∀ u, typePart b = some u → ArgumentType inv ctx nc u)
    (consts : ∀ c, Subterm a (.constant c) → ConstScoped nc c) (g : FnTy) (part : fnPart a = some g) :
    FnType inv ctx nc g := by
  cases a with
  | fnParam j =>
    simp only [fnPart, Option.some.injEq] at part
    subst part
    exact ⟨trivial, trivial⟩
  | function r ys =>
    simp only [fnPart, Option.some.injEq] at part
    subst part
    have ts (u : Ty) (hu : u ∈ typeParts ys) : ArgumentType inv ctx nc u := by
      obtain ⟨y, hy, part⟩ := PartTypes.mem_typeParts hu
      exact types y (.function r ys y y hy (.self y)) u part
    have fs := fnTypes_of ys (fun y hy b sub => types b (.function r ys y b hy sub))
      (fun y hy c sub => consts c (.function r ys y _ hy sub))
    exact ⟨applied_fn.mpr ⟨fun u hu => (ts u hu).1, fun g hg => (fs g hg).1⟩,
      scoped_fn.mpr ⟨fun u hu => (ts u hu).2,
        fun c hc => consts c (.function r ys _ _ (GeneratedProof.constant_mem hc) (.self _)),
        fun g hg => (fs g hg).2⟩⟩
  | _ => simp [fnPart] at part

theorem fnTypes_of (ys : List Argument)
    (types : ∀ y ∈ ys, ∀ b, Subterm y b → ∀ u, typePart b = some u → ArgumentType inv ctx nc u)
    (consts : ∀ y ∈ ys, ∀ c, Subterm y (.constant c) → ConstScoped nc c) :
    ∀ g ∈ fnParts ys, FnType inv ctx nc g := by
  cases ys with
  | nil => simp [fnParts]
  | cons y ys =>
    intro g hg
    rw [fnParts, List.mem_append] at hg
    rcases hg with head | tail
    · exact fnType_of y (types y List.mem_cons_self) (consts y List.mem_cons_self) g (by simpa using head)
    · exact fnTypes_of ys (fun z hz => types z (List.mem_cons_of_mem _ hz))
        (fun z hz => consts z (List.mem_cons_of_mem _ hz)) g tail
end

theorem ArgumentType.bool (program : ProgramInventory inv) : ArgumentType inv ctx nc Ty.bool := by
  obtain ⟨own, eq⟩ := program
  let d : Decl := { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }
  refine ArgumentType.named ⟨d, ?_, rfl, .inl rfl, rfl⟩ (by simp) (by simp) (by simp)
  unfold Inventory.find?
  rw [eq]
  rfl

theorem ArgumentType.run {b : Bool} : ArgumentType inv ctx nc (.run b t) ↔ ArgumentType inv ctx nc t :=
  and_congr applied_run scoped_run

/-- The fixed heads of a template lie in every scope. -/
theorem argumentBuilders : RootRows.Builders inv (ArgumentType inv ctx nc) (ConstScoped nc) := by
  refine ⟨ArgumentType.unit, ?_, ?_, fun _ => True.intro,
    fun _ _ _ _ arity tys cs => ArgumentType.named arity tys cs fun _ h => nomatch h⟩
  · intro b s prim
    simp [ArgumentType, Applied, Inventory.Applies, Scoped,
      Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  · intro b prim
    simp [ArgumentType, Applied, Inventory.Applies, Scoped,
      Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]

theorem ArgumentType.element (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc ((elementType inv t).getD .unit) := by
  unfold elementType
  split
  · exact ⟨(applied_named.mp h.1).2.1 _ List.mem_cons_self,
      (scoped_named.mp h.2).1 _ List.mem_cons_self⟩
  · exact ArgumentType.run.mp h
  · exact ArgumentType.unit

/-- A prelude type of one type parameter and no other, at an argument type. -/
theorem ArgumentType.prelude {name : String}
    (found : (inv.find? (.prelude name)).map (fun d => (d.tparams.length, d.cparams, d.fparams)) =
      some (1, 0, 0)) (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc (.named (.prelude name) [t] [] []) := by
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨nt, rest⟩ := Prod.mk.inj e
  obtain ⟨nc', nf⟩ := Prod.mk.inj rest
  refine ArgumentType.named ⟨d, hd, nt.symm, .inl nc'.symm, nf.symm⟩ ?_ (by simp) (by simp)
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact h

theorem ArgumentType.option (program : ProgramInventory inv) (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc (Ty.option t) := by
  obtain ⟨own, eq⟩ := program
  refine ArgumentType.prelude (name := "Option") ?_ h
  unfold Inventory.find?
  rw [eq]
  rfl

theorem ArgumentType.entries (program : ProgramInventory inv) (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc (Ty.entries t) := by
  obtain ⟨own, eq⟩ := program
  refine ArgumentType.prelude (name := "Entries") ?_ h
  unfold Inventory.find?
  rw [eq]
  rfl

namespace Scope

open Modules (Param TyW Site)

/-! ## Projections -/

private theorem capacityForm {id : DeclId} (h : RuntimeForm id) :
    id = .prelude "Array" ∨ id = .prelude "Slots" ∨ id = .prelude "Ring" := by
  obtain ⟨r, s, hr, hs, place, storage⟩ := h
  unfold namedRow at hr
  split at hr <;> (try split at hr) <;> cases hr
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr rfl)
    | exact absurd place (by decide)
    | rw [namedRow] at hs
      cases hs
      exact absurd storage (by decide)

/-- A runtime capacity is absent from the arguments. Its fields can
nevertheless be selected by name. They are all u64 measures. -/
private theorem runtimeField {id : DeclId} {d : Decl} {f : Field}
    (program : ProgramInventory inv) (form : RuntimeForm id) (hd : inv.find? id = some d)
    (hf : f ∈ d.allFields) : f.ty = Ty.u64 := by
  have fields : (inv.find? id).map (fun x => x.allFields.map (·.ty)) =
      some (List.replicate d.allFields.length Ty.u64) := by
    obtain ⟨own, eq⟩ := program
    have same : (inv.find? id).map (fun x => x.allFields.map (·.ty)) =
        (inv.find? id).map (fun x => List.replicate x.allFields.length Ty.u64) := by
      unfold Inventory.find?
      rw [eq]
      rcases capacityForm form with rfl | rfl | rfl <;> rfl
    rw [same, hd]
    rfl
  rw [hd, Option.map_some] at fields
  have mem : f.ty ∈ d.allFields.map (·.ty) := List.mem_map.mpr ⟨f, hf, rfl⟩
  rw [Option.some.inj fields] at mem
  exact (List.mem_replicate.mp mem).2

/-- Both an ordinary selector and a payload selector find a field in
the same declaration, before substitution of its actuals. -/
theorem field_mem {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {d : Decl}
    {name : String} {variant : Option String} {u : Ty} {ro : Bool} {owner : DeclId}
    (hd : inv.find? id = some d)
    (get : fieldOf inv (.named id ts cs fs) name variant = some (u, ro, owner)) :
    ∃ f ∈ d.allFields, u = f.ty.subst ts cs fs := by
  simp only [fieldOf, hd, Option.bind_some] at get
  obtain ⟨f, found, e⟩ := Option.map_eq_some_iff.mp get
  cases e
  refine ⟨f, ?_, rfl⟩
  have mem := List.mem_of_find?_eq_some found
  rw [Decl.allFields, List.mem_append]
  cases variant with
  | none => exact .inl mem
  | some v =>
    cases ev : d.variants.find? (fun x => x.name == v) with
    | none => simp [ev] at mem
    | some x =>
      exact .inr (List.mem_flatMap.mpr ⟨x, List.mem_of_find?_eq_some ev, by simpa [ev] using mem⟩)

theorem field {name : String} {variant : Option String} {u : Ty} {ro : Bool} {owner : DeclId}
    (decls : Declarations inv) (h : ArgumentType inv ctx nc t)
    (get : fieldOf inv t name variant = some (u, ro, owner)) : ArgumentType inv ctx nc u := by
  cases t with
  | named id ts cs fs =>
    obtain ⟨⟨d, hd, nt, hc, _⟩, args, afns⟩ := applied_named.mp h.1
    obtain ⟨types, consts, sfns⟩ := scoped_named.mp h.2
    obtain ⟨f, hf, rfl⟩ := field_mem hd get
    rcases hc with count | ⟨rfl, form⟩
    · obtain ⟨ap, scope, _⟩ := decls.2.2.2 _ d (find_mem hd) f hf
      rw [← nt, ← count] at scope
      exact ⟨ap.subst args cs afns, scope.subst types consts sfns⟩
    · rw [runtimeField decls.1 form hd hf]
      exact ArgumentType.u64
  | _ => cases get

/-- A field of the declaration a nominal names, at the nominal's arguments. -/
theorem declFields {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {u : Ty}
    (decls : Declarations inv) (h : ArgumentType inv ctx nc (.named id ts cs fs))
    (mem : u ∈ declFieldTys inv (.named id ts cs fs) ts cs fs) : ArgumentType inv ctx nc u := by
  obtain ⟨⟨d, hd, nt, hc, _⟩, args, afns⟩ := applied_named.mp h.1
  obtain ⟨types, consts, sfns⟩ := scoped_named.mp h.2
  simp only [declFieldTys, Inventory.declOf, hd, List.mem_map] at mem
  obtain ⟨f, hf, rfl⟩ := mem
  rcases hc with count | ⟨rfl, form⟩
  · obtain ⟨ap, scope, _⟩ := decls.2.2.2 _ d (find_mem hd) f hf
    rw [← nt, ← count] at scope
    exact ⟨ap.subst args cs afns, scope.subst types consts sfns⟩
  · rw [runtimeField decls.1 form hd hf]
    exact ArgumentType.u64

/-- Each type one TYPE-9 step below a type of the domain is in the domain. -/
theorem part (decls : Declarations inv) (h : ArgumentType inv ctx nc t)
    {u : Ty} {s : ValuePlace} (mem : (u, s) ∈ placeStepTys inv t) : ArgumentType inv ctx nc u := by
  cases t with
  | named id ts cs fs =>
    have arg : ∀ v ∈ ts.take 1, ArgumentType inv ctx nc v := fun v hv =>
      ⟨(applied_named.mp h.1).2.1 v (List.mem_of_mem_take hv),
        (scoped_named.mp h.2).1 v (List.mem_of_mem_take hv)⟩
    simp only [placeStepTys] at mem
    split at mem
    all_goals first
      | (simp at mem; done)
      | (obtain ⟨v, hv, e⟩ := List.mem_map.mp mem
         cases e
         first
           | exact arg _ hv
           | exact ArgumentType.option decls.1 (arg _ hv)
           | exact declFields decls h hv)
  | _ => simp [placeStepTys] at mem

/-- Include the referent while following a reference. A referent can
become the type of a value through a place step. -/
def Has (P : Ty → Prop) : MT → Prop
  | .owned u | .ref (.one u) | .ref (.run _ u) => P u
  | .unread _ => True

theorem fieldHas {P : Ty → Prop} {t ft : Ty} {name : String} {v : Option String} (h : P ft) :
    Has P (fieldMode inv t name v ft) := by
  unfold fieldMode
  split
  · exact h
  · trivial

theorem armHas {P : Ty → Prop} {m : MT} (h : Has P m) (through : Bool) : Has P (armMode through m) := by
  cases m with
  | owned t => cases through <;> exact h
  | ref k => exact h
  | unread r => trivial

abbrev Mode (inv : Inventory) (ctx : List Bound) (nc : Nat) :=
  Has (ArgumentType inv ctx nc)

theorem paramMode {sc : NameScope} {x : Param}
    (h : ArgumentType inv ctx nc (elabTy! sc none x.ty)) : Mode inv ctx nc (paramMT sc x) := by
  unfold paramMT
  cases read : declaredTy sc x.ty with
  | none => trivial
  | some u =>
    rw [declaredTy_some read] at h
    dsimp only
    split
    · cases u <;> first | exact h | exact ArgumentType.run.mp h
    · exact h

variable {ts : List Ty} {cs : List CArg} {fs : List FnTy}

theorem modeSubst {m : MT} {src : List Bound} {n : Nat} (h : Mode inv src n m)
    (nt : src.length = ts.length) (nconst : n = cs.length)
    (args : ∀ u ∈ ts, ArgumentType inv ctx nc u) (consts : ∀ a ∈ cs, ConstScoped nc a)
    (fns : ∀ g ∈ fs, FnType inv ctx nc g) :
    Mode inv ctx nc (m.subst ts cs fs) := by
  have sub (u : Ty) (hu : ArgumentType inv src n u) : ArgumentType inv ctx nc (u.subst ts cs fs) := by
    have scope := hu.2
    rw [nt, nconst] at scope
    exact ⟨hu.1.subst (fun x hx => (args x hx).1) cs (fun g hg => (fns g hg).1),
      scope.subst (fun x hx => (args x hx).2) consts (fun g hg => (fns g hg).2)⟩
  cases m with
  | owned u => exact sub u h
  | ref k => cases k <;> exact sub _ h
  | unread _ => trivial

theorem signatureMode {n : String} {sig : Modules.Sig}
    (h : SignatureTypes inv n sig) (x : Param) (hx : x ∈ sig.params ++ sig.results) :
    let sc := preludeScope n sig
    Mode inv (boundsOf sc sc.d) (constBinders sig.generics).length (paramMT sc x) := by
  obtain ⟨u, ok, _, _, hu⟩ := h.1 x hx
  apply paramMode
  simp only [elabTy!, ok]
  exact hu

/-! ## Expanded signatures -/

variable {sc : NameScope} {pt : Point} {s : Site}

abbrev ncOf (sc : NameScope) := (constBinders sc.d.header.generics).length
abbrev domain (sc : NameScope) (inv : Inventory) := ArgumentType inv (boundsOf sc sc.d) (ncOf sc)
abbrev modes (sc : NameScope) (inv : Inventory) := Mode inv (boundsOf sc sc.d) (ncOf sc)

theorem nconst (sc : NameScope) : (header sc).count .const = ncOf sc :=
  PartTypes.header_consts sc

theorem actualCounts (xs : List XArg) :
    (xs.map XArg.kindOf).count .ty = (XArg.types xs).length ∧
    (xs.map XArg.kindOf).count .const = (XArg.consts xs).length := by
  unfold XArg.types XArg.consts
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, List.count_cons, ih.1, ih.2, XArg.kindOf,
      List.filterMap_cons, List.length_cons] <;> exact ⟨rfl, rfl⟩

theorem lengths {xs : List XArg} (agree : kindsAgree (expandParams sc sc.d.header.generics) xs = true) :
    (boundsOf sc sc.d).length = (XArg.types xs).length ∧ ncOf sc = (XArg.consts xs).length := by
  have nt : (header sc).count .ty = (boundsOf sc sc.d).length := PartTypes.header_types sc
  unfold kindsAgree at agree
  have eq := beq_iff_eq.mp agree
  rw [← nt, ← nconst, header_eq, eq]
  exact actualCounts xs

/-- The expanded list gives a signature substitution its types and consts;
the complete reader gives its functions. -/
def Fits (sc : NameScope) (inv : Inventory) : XArg → Prop
  | .ty t => domain sc inv t
  | .c a => ConstScoped (ncOf sc) a
  | _ => True

structure Actuals (sc : NameScope) (inv : Inventory) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : Prop where
  types : ∀ t ∈ ts, domain sc inv t
  consts : ∀ a ∈ cs, ConstScoped (ncOf sc) a
  fns : ∀ g ∈ fs, FnType inv (boundsOf sc sc.d) (ncOf sc) g

theorem projection {xs : List XArg} {φ : List FnTy} (ok : ∀ x ∈ xs, Fits sc inv x)
    (fns : ∀ g ∈ φ, FnType inv (boundsOf sc sc.d) (ncOf sc) g) :
    Actuals sc inv (XArg.types xs) (XArg.consts xs) φ := by
  refine ⟨?_, ?_, fns⟩
  · intro u hu
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hu
    have h := ok x hx
    cases x <;> cases e
    exact h
  · intro a ha
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp ha
    have h := ok x hx
    cases x <;> cases e
    exact h

theorem instantiate {dst : NameScope} {xs : List XArg} {φ : List FnTy} {m : MT} (hm : modes dst inv m)
    (agree : kindsAgree (expandParams dst dst.d.header.generics) xs = true)
    (ok : ∀ x ∈ xs, Fits sc inv x) (fns : ∀ g ∈ φ, FnType inv (boundsOf sc sc.d) (ncOf sc) g) :
    modes sc inv (m.subst (XArg.types xs) (XArg.consts xs) φ) := by
  obtain ⟨nt, n⟩ := lengths (sc := dst) agree
  exact modeSubst hm nt n (projection ok fns).types (projection ok fns).consts fns

/-! ## The written items of one declaration -/

theorem constScope {n : Nat} {a : CArg} (h : constInScope n a = true) : ConstScoped n a := by
  induction a with
  | op _ _ _ left right =>
    rw [constInScope, Bool.and_eq_true] at h
    exact And.intro (left h.1) (right h.2)
  | param => simpa only [ConstScoped, constInScope, decide_eq_true_eq] using h
  | _ => trivial

structure Items (sc : NameScope) (inv : Inventory) : Prop where
  expand : WrittenExpansions sc
  full : ∀ s a, ArgumentUse sc s a → Projectable sc a
  valid : ∀ s a, ArgumentUse sc s a → ∀ u, typePart a = some u → domain sc inv u
  fns : ∀ s a, ArgumentUse sc s a → ∀ g, fnPart a = some g → FnType inv (boundsOf sc sc.d) (ncOf sc) g

/-- The checks of one declaration, selected from those of every program. -/
theorem applicationOf (ea : ExpandedArguments) (checked : CheckedScope sc inv) :
    ApplicationChecks sc := by
  obtain ⟨hm, hd, same, _, clean, _⟩ := checked
  have application := (ea.1 sc.pr sc.l3 sc.p sc.m hm clean).2 _ _ hd
  rwa [← same] at application

/-- Complete records close the bindings each use reads. -/
theorem itemsOf (application : ApplicationChecks sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (source : SourceFormat sc.p) (checked : CheckedScope sc inv) : Items sc inv := by
  obtain ⟨_, hd, _, _, _, eq⟩ := checked
  have valid := source.genericParams (sc := sc) hd
  have uses := (application.kinds pass).uses
  refine ⟨(application.complete pass source.shape).1,
    fun s a ha => uses.projection s a ha (source.useBindings valid s a), ?_, ?_⟩
  · intro site a ha u hu
    have h := uses.projectedType site a (.inr ha) (source.useBindings valid site a) a (.self _) u hu
    rw [nconst] at h
    exact eq.symm ▸ h
  · intro site a ha g hg
    refine fnType_of a (fun b sub u hu => ?_) (fun c sub => ?_) g hg
    · have h := uses.projectedType site a (.inr ha) (source.useBindings valid site a) b sub u hu
      rw [nconst] at h
      exact eq.symm ▸ h
    · have full : fullArgument sc (header sc) (.constant c) = true :=
        uses.projection site a ha (source.useBindings valid site a) _ sub
      rw [fullArgument, nconst] at full
      exact constScope full

theorem items (ea : ExpandedArguments) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (source : SourceFormat sc.p) (checked : CheckedScope sc inv) : Items sc inv :=
  itemsOf (applicationOf ea checked) pass source checked

theorem Items.list (items : Items sc inv) (encoding : ArgumentEncoding)
    {ws : List TyW} {as : List Argument} (exp : Expands sc pt s ws as)
    (use : ∀ a ∈ as, ArgumentUse sc s a) :
    ∃ xs, fromMemo sc pt s [] ws = some xs ∧ ∀ x ∈ xs, Fits sc inv x := by
  obtain ⟨_, faithful⟩ := encoding
  obtain ⟨xs, ok, types, consts, _⟩ := faithful.2.2.2.2.1 _ _ _ _ _ exp
  refine ⟨xs, congrArg Prod.fst ok, ?_⟩
  intro x hx
  cases x with
  | ty u =>
    have hu : u ∈ XArg.types xs := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
    rw [types] at hu
    obtain ⟨a, ha, part⟩ := PartTypes.mem_typeParts hu
    exact items.valid s a (use a ha) u part
  | c a =>
    have ha : a ∈ XArg.consts xs := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
    rw [consts] at ha
    have full : fullArgument sc (header sc) (.constant a) = true :=
      items.full s _ (use _ (GeneratedProof.constant_mem ha)) _ (.self _)
    rw [fullArgument, nconst] at full
    exact constScope full
  | _ => trivial

def ExpandedItem (sc : NameScope) (P : Ty → Prop) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∃ xs m, (expandItemAt (FullArguments.bound sc.p + 1) sc pt s w).run [] = (.ok xs, m) ∧
    ∀ u, XArg.ty u ∈ xs → P u

theorem Items.body {P : Ty → Prop} (items : Items sc inv) (encoding : ArgumentEncoding)
    {w : TyW} (written : WrittenItem sc pt s w)
    (project : ∀ a, ItemAt sc pt s w a → ∀ u, typePart a = some u → P u) :
    ∀ v, referentItems sc pt s w = [v] → ExpandedItem sc P pt s v := by
  intro v single
  obtain ⟨as, exp, _⟩ := items.expand pt s w written
  obtain ⟨_, faithful⟩ := encoding
  have one := exp
  rw [single] at one
  obtain ⟨xs, read, types, _⟩ := faithful.2.2.2.2.1 _ _ _ _ _ one
  have ok : fromMemo sc pt s [] [v] = some xs := congrArg Prod.fst read
  obtain ⟨ys, m, zs, step, tail, rfl⟩ := splitExpansion ok
  rw [fromNil] at tail
  cases tail
  rw [List.append_nil] at types
  refine ⟨ys, m, step, ?_⟩
  intro u hu
  have mem : u ∈ XArg.types ys := List.mem_filterMap.mpr ⟨_, hu, rfl⟩
  rw [types] at mem
  obtain ⟨a, ha, proj⟩ := PartTypes.mem_typeParts mem
  exact project a ⟨as, exp, ha⟩ u proj

/-! ## The state threaded through the place and statement walks -/

open TypingState (Returns returnsBind returnsPure returnsAfter returnsYield returnsLoop Next)
open Modules (PlaceW AtomW ExprW CallW StmtW indexed)

variable {α β : Type} {cx : TCtx}

def WhenSome (P : α → Prop) : Option α → Prop
  | none => True
  | some x => P x

/-- Properties of values that survive place selection and binding. A
run can occur at the head of a place, even when it cannot be a value. -/
structure Rules (inv : Inventory) (P : Ty → Prop) : Prop where
  unit : P .unit
  u64 : P Ty.u64
  first : ∀ {id u ts cs fs}, P (.named id (u :: ts) cs fs) → P u
  run : ∀ {b t}, P (.run b t) → P t
  option : ∀ {t}, P t → P (Ty.option t)
  entries : ∀ {t}, P t → P (Ty.entries t)
  field : ∀ {t name variant u ro owner}, P t →
    fieldOf inv t name variant = some (u, ro, owner) → P u

private theorem domainRules (sc : NameScope) (decls : Declarations inv) :
    Rules inv (domain sc inv) := by
  refine ⟨ArgumentType.unit, ArgumentType.u64, ?_, fun h => ArgumentType.run.mp h,
    fun h => ArgumentType.option decls.1 h, fun h => ArgumentType.entries decls.1 h,
    fun h get => field decls h get⟩
  intro id u ts cs fs h
  exact ⟨(applied_named.mp h.1).2.1 _ List.mem_cons_self, (scoped_named.mp h.2).1 _ List.mem_cons_self⟩

variable {P : Ty → Prop} {last : TCtx}

def Valid (P : Ty → Prop) (ls : Locals) : Prop :=
  ∀ x ∈ ls, Has P x.2.mt

theorem Valid.append {ls more} (l : Valid P ls) (r : Valid P more) :
    Valid P (ls ++ more) :=
  fun x hx => (List.mem_append.mp hx).elim (l x) (r x)

theorem Valid.one {k v} (h : Has P (LocalTy.mt v)) : Valid P [(k, v)] := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact h

theorem Valid.lookup {ls : Locals} (ok : Valid P ls) {k v}
    (h : ls.lookup k = some v) : Has P v.mt := by
  induction ls with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨key, lt⟩ := x
    rw [List.lookup] at h
    split at h
    · cases h
      exact ok _ List.mem_cons_self
    · exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) h

def Target (P : Ty → Prop) : Ty → Prop
  | .run _ u => P u
  | t => P t

/-- Place roots read a const binder of this header or an actual
named-constant declaration. All other roots are in the local table. -/
structure Roots (P : Ty → Prop) (sc : NameScope) (pt : Point) (p : PlaceW) : Prop where
  param : ∀ name, Target P ((constParamTy sc name).getD Ty.u64)
  item : ∀ m n d, lookup sc (placeBaseUse p pt) = .ok (.target (.decl (.decl m n) d) .namedConst) →
    ∀ t, namedConstTy sc m n = some t → Target P (t.subst [] [] [])

abbrev PlaceAcc := PlaceTy × Bool × Nat
def PlaceMode (P : Ty → Prop) : MT → Prop
  | .owned u => Target P u
  | .ref k => Has P (.ref k)
  | .unread _ => True

private theorem fieldPlace {t ft : Ty} {name : String} {v : Option String} (h : Target P ft) :
    PlaceMode P (fieldMode inv t name v ft) := by
  unfold fieldMode
  split
  · exact h
  · trivial

private theorem constPlace {o : Option Ty} (h : ∀ t, o = some t → Target P (t.subst [] [] [])) :
    PlaceMode P (constMode o) := by
  cases o with
  | none => trivial
  | some t => exact h t rfl

theorem Rules.target (rules : Rules inv P) {t : Ty} (h : P t) : Target P t := by
  cases t <;> first | exact h | exact rules.run h

theorem Rules.placeMode (rules : Rules inv P) {m : MT} (h : Has P m) : PlaceMode P m := by
  cases m with
  | owned => exact rules.target h
  | ref => exact h
  | unread => trivial

theorem Rules.selected (rules : Rules inv P) {t name variant u ro owner}
    (h : Target P t) (get : fieldOf inv t name variant = some (u, ro, owner)) : Target P u := by
  cases t with
  | named => exact rules.target (rules.field h get)
  | _ => cases get

theorem Rules.element (rules : Rules inv P) {t : Ty} (h : Target P t) :
    P ((elementType inv t).getD .unit) := by
  unfold elementType
  split
  · exact rules.first h
  · exact h
  · exact rules.unit

theorem Rules.subscript (rules : Rules inv P) {t : Ty} {page keySet : Bool} (h : Target P t) :
    Target P (subscriptType inv page keySet t) := by
  unfold subscriptType
  dsimp only
  split
  · exact rules.element h
  split
  · split
    · split
      · exact rules.entries (rules.first h)
      · exact rules.option (rules.first h)
    · exact rules.unit
  · exact rules.target (rules.element h)

theorem Rules.range (rules : Rules inv P) {t r : Ty} (h : Target P t)
    (get : rangeReference inv t = some r) : Target P r := by
  unfold rangeReference at get
  split at get
  · cases get
    exact rules.first h
  · cases get
    exact h
  · cases get
    exact rules.first h
  · cases get
    exact h
  · cases get

def placeOK (P : Ty → Prop) (acc : PlaceAcc) : Prop :=
  PlaceMode P acc.1.mt

set_option maxHeartbeats 3000000 in
private theorem walk {p : PlaceW} {how : PlaceUse} {offs : List (List (Option MT))} (rules : Rules cx.inv P)
    (roots : Roots P cx.sc pt p) (locals : Valid P cx.locals) :
    Returns (walkTy cx pt p how offs) (WhenSome fun pl => PlaceMode P pl.mt) := by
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
  have base : PlaceMode P start.mt := by
    unfold foundTy at initial
    split at initial
    · split at initial
      · cases initial
        exact roots.param _
      · split at initial
        · rename_i lt hlt
          cases initial
          exact rules.placeMode (locals.lookup hlt)
        · cases initial
    · cases initial
      exact constPlace (roots.item _ _ _ get)
    · cases initial
  refine returnsBind (returnsLoop (P := placeOK P) base ?_) ?_
  · rintro step _ ⟨⟨mt, root⟩, ok, k⟩ valid
    change PlaceMode P mt at valid
    dsimp only
    split
    · split
      all_goals repeat' first
        | with_reducible refine returnsYield ?_
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | exact valid
        | exact rules.u64
        | exact rules.target valid
        | exact rules.element valid
        | exact rules.subscript valid
        | exact rules.range valid (by assumption)
        | exact True.intro
        | dsimp only [Next, placeOK]
        | split
      · rename_i selected _ _
        exact fieldPlace (rules.selected valid selected)
      · rename_i selected _
        exact fieldPlace (rules.selected valid selected)
    · exact returnsPure valid
  · rintro ⟨pl, ok, k⟩ h
    apply returnsPure
    split
    · exact h
    · exact True.intro

/-- A place's type does not read its offsets' own sources: their types only
select the kind of a map's subscript. -/
private theorem place {p : PlaceW} {how : PlaceUse} (rules : Rules cx.inv P)
    (roots : Roots P cx.sc pt p) (locals : Valid P cx.locals) :
    Returns (placeTy cx pt p how) (WhenSome fun pl => PlaceMode P pl.mt) := by
  unfold placeTy
  exact returnsAfter fun _ => walk rules roots locals

def AtomSource (P : Ty → Prop) (sc : NameScope) (pt : Point) : AtomW → Prop
  | .lit _ w site => ∀ u, elabTy sc pt site w = .ok u → P u
  | .read p | .move p | .borrow p => Roots P sc pt p

private theorem suffix {w : TyW} (source : ∀ u, elabTy cx.sc pt s w = .ok u → P u) :
    Returns (cx.elab pt s w) (WhenSome P) := by
  unfold TCtx.elab
  split
  · exact returnsPure (source _ (by assumption))
  · exact returnsAfter fun _ => returnsPure True.intro
  · exact returnsPure True.intro

private theorem placeValue {t : Ty} (h : Target P t)
    (no : ∀ b u, t = .run b u → False) : P t := by
  cases t <;> first | exact h | exact (no _ _ rfl).elim

private theorem readValue {pl : PlaceTy} (h : PlaceMode P pl.mt)
    (no : ∀ b u r, pl = ⟨.owned (.run b u), r⟩ → False) : Has P pl.mt := by
  obtain ⟨mt, r⟩ := pl
  cases mt with
  | ref => exact h
  | unread => trivial
  | owned t =>
    exact placeValue h fun b u eq => by subst t; exact no b u r rfl

set_option maxHeartbeats 1200000 in
theorem atom {a : AtomW} (rules : Rules cx.inv P) (locals : Valid P cx.locals)
    (source : AtomSource P cx.sc pt a) :
    Returns (atomTy cx pt a) (WhenSome (Has P)) := by
  cases a <;> rw [atomTy] <;> rw [AtomSource] at source
  all_goals try
    rw [offsetTy]
    refine returnsAfter fun _ => ?_
  all_goals try unfold placeReadTy
  all_goals try unfold borrowTy
  all_goals repeat' first
    | with_reducible refine returnsBind (walk rules source locals) (fun pl good => ?_)
    | with_reducible refine returnsBind (suffix source) (fun ty good => ?_)
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact True.intro
    | exact rules.unit
    | assumption
    | exact readValue (by assumption) (by assumption)
    | exact placeValue (by assumption) (by assumption)
    | dsimp only [WhenSome, PlaceMode, Has, Target] at *
    | split

/-! ## Calls and expressions -/

def arguments (sc : NameScope) (inv : Inventory) (pt : Point) (s : Site)
    (ws : List TyW) : Prop :=
  WhenSome (fun xs => (∀ x ∈ xs, Fits sc inv x) ∧ ∀ φ, writtenFns sc pt s ws = some φ →
    (∀ g ∈ φ, FnType inv (boundsOf sc sc.d) (ncOf sc) g) ∧
      φ.length = (xs.map XArg.kindOf).count .fn) (expandArgs sc pt s ws).1

private theorem fitsOf {ws : List TyW} {xs : List XArg} (h : arguments sc inv pt s ws)
    (read : (expandArgs sc pt s ws).1 = some xs) : ∀ x ∈ xs, Fits sc inv x := by
  unfold arguments at h
  rw [read] at h
  exact h.1

private theorem fnsOf {ws : List TyW} {xs : List XArg} {φ : List FnTy} (h : arguments sc inv pt s ws)
    (read : (expandArgs sc pt s ws).1 = some xs) (fns : writtenFns sc pt s ws = some φ) :
    (∀ g ∈ φ, FnType inv (boundsOf sc sc.d) (ncOf sc) g) ∧
      φ.length = (xs.map XArg.kindOf).count .fn := by
  unfold arguments at h
  rw [read] at h
  exact h.2 φ fns

private theorem mapM_mem {γ : Type} {f : γ → Option Ty} :
    ∀ {xs : List γ} {ys : List Ty}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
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

/-- An operation reads its written arguments only as types. -/
theorem opTypes {name : String} {xs : List XArg} {ts : List Ty}
    (h : operationTypes name xs = some ts) :
    ∀ u ∈ ts, u ∈ XArg.types xs := by
  unfold operationTypes at h
  split at h
  · cases h
    exact fun _ hu => hu
  · cases h

private theorem faultFree {c : CallW} {id : DeclId} {hdr : ConstructionHeader} {ks : List Kind}
    (h : constructionFault c id hdr ks = none) : hdr.kinds = ks := by
  unfold constructionFault at h
  split at h
  · cases h
  · split at h
    · rename_i same
      exact beq_iff_eq.mp same
    · cases h

/-- A construction header counts the parameters of the inventory's
declaration for the same identity. -/
def HeaderArity (sc : NameScope) (inv : Inventory) : Prop :=
  ∀ id d hdr, inv.find? id = some d → constructionHeader sc id = some hdr →
    hdr.kinds.count .ty = d.tparams.length ∧ hdr.kinds.count .const = d.cparams ∧
      hdr.kinds.count .fn = d.fparams

/-- An accepted application names the same introduction at every site. -/
private theorem memberOk {r : Modules.DeclRef} {c : CallW} {pt : Point} {x : Nat × Modules.Generic}
    (h : memberApp sc r c pt = .ok x) : memberApp sc r c = .ok x := by
  unfold memberApp at h ⊢
  cases hb : c.bare with
  | nil =>
    cases ha : introductions sc r with
    | nil => simp [hb, ha] at h
    | cons y ys =>
      cases ys with
      | nil => simpa [hb, ha] using h
      | cons z zs => simp [hb, ha] at h
  | cons w ws => simpa [hb] using h

variable {c : CallW}

def Constructed (P : Ty → Prop) (sc : NameScope) (inv : Inventory) (pt : Point)
    (c : CallW) (id : DeclId) : Prop :=
  ∀ d, inv.find? id = some d → ∀ args, (expandArgs sc pt c.site c.bare).1 = some args →
    ∀ hdr, constructionHeader sc id = some hdr → constructionFault c id hdr (args.map XArg.kindOf) = none →
      ∀ φ, writtenFns sc pt c.site c.bare = some φ → P (.named id (XArg.types args) (XArg.consts args) φ)

private theorem construction {id : DeclId} {v : Option String}
    (source : Constructed P cx.sc cx.inv pt c id) :
    Returns (constructionTy cx pt c id v) (WhenSome (Has P)) := by
  suffices typed : Returns (constructedTy cx pt c id v) (WhenSome (Has P)) by
    unfold constructionTy
    refine returnsBind typed fun result ok => ?_
    repeat' first
      | exact returnsPure ok
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split
      | dsimp only
  unfold constructedTy
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  rename_i d found
  split
  · refine returnsAfter fun _ => returnsAfter fun _ => ?_
    dsimp only
    split
    · exact returnsAfter fun _ => returnsPure True.intro
    · exact returnsPure True.intro
  refine returnsAfter fun _ => ?_
  cases known : constructionHeader cx.sc id with
  | none =>
    simp only
    exact returnsAfter fun _ => returnsPure True.intro
  | some hdr =>
    simp only
    cases fault : (argumentKinds cx.sc pt c.site c.bare).bind (constructionFault c id hdr) with
    | some r =>
      simp only
      exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
    | none =>
      simp only
      cases read : (expandArgs cx.sc pt c.site c.bare).1 with
      | none =>
        simp only
        exact returnsAfter fun _ => returnsPure True.intro
      | some args =>
        simp only
        rw [argumentKinds_of read, Option.bind_some] at fault
        cases fns : writtenFns cx.sc pt c.site c.bare with
        | none =>
          simp only
          exact returnsAfter fun _ => returnsPure True.intro
        | some φ =>
          simp only
          exact returnsAfter fun _ => returnsPure (source d found args read hdr known fault φ fns)

def resolved (sc : NameScope) (inv : Inventory) (pt : Point) (c : CallW) :=
  ((resolveCallee (TCtx.of sc inv) pt c).run {}).1

/-- Resolution depends on the declaration, never on the inferred local
types or on diagnostics already collected. -/
theorem resolve :
    Returns (resolveCallee cx pt c) (fun x => x = resolved cx.sc cx.inv pt c) := by
  suffices ∀ s t, ((resolveCallee cx pt c).run s).1 = ((resolveCallee cx pt c).run t).1 from
    ⟨fun st => this st {}⟩
  unfold resolveCallee
  repeat' first | exact fun _ _ => rfl | dsimp only | split

theorem resolveAt {target : Option CalleeIs}
    (get : (Id.run ((resolveCallee (TCtx.of cx.sc cx.inv) pt c).run {})).1 = target) :
    Returns (resolveCallee cx pt c) (fun x => x = target) :=
  ⟨fun s => ((resolve (cx := cx) (pt := pt) (c := c)).run s).trans get⟩

def signatures (sc : NameScope) (inv : Inventory) (c : CallW) : Option CalleeIs → Prop
  | some (.source m f d) =>
    let dst := NameScope.of sc.pr sc.l3 sc.p m f d
    ∀ x ∈ d.header.results, modes dst inv (paramMT dst x)
  | some (.formal g) =>
    ∀ sig, g.fnSig = some sig → ∀ x ∈ sig.results, modes sc inv (paramMT sc x)
  | some (.member r iface _) =>
    ∀ mem ∈ iface.members, ∀ i g, memberApp sc r c = .ok (i, g) →
      ∀ dst, scopeOf sc r iface = some dst → ∀ x ∈ mem.sig.results,
        modes sc inv ((paramMT dst x).subst
          ((g.binders.filter Modules.isTypeId).map fun b => Ty.param (typeParamIndex sc.d b))
          ((g.binders.filter (!Modules.isTypeId ·)).map fun b => CArg.param (constParamIndex sc.d b)) [])
  | _ => True

structure CallSource (sc : NameScope) (inv : Inventory) (pt : Point) (c : CallW) : Prop where
  params : arguments sc inv pt c.site c.targs
  bare : arguments sc inv pt c.site c.bare
  results : signatures sc inv c (resolved sc inv pt c)
  arity : HeaderArity sc inv

def Results (P : Ty → Prop) (ms : List MT) : Prop :=
  ∀ m ∈ ms, Has P m

def Supplied (P : Ty → Prop) (sc : NameScope) (pt : Point) (c : CallW)
    (dst : NameScope) (rs : List Param) : Prop :=
  ∀ xs, (expandArgs sc pt c.site c.targs).1 = some xs →
    kindsAgree (expandParams dst dst.d.header.generics) xs = true →
      ∀ φ, writtenFns sc pt c.site c.targs = some φ →
        Results P (rs.map fun x => (paramMT dst x).subst (XArg.types xs) (XArg.consts xs) φ)

/-- The generic arguments the operands of a window or exchange call supply:
types alone [OP-10, OP-11]. -/
def OperandArgs (P : Ty → Prop) (n : String) (xs : List XArg) : Prop :=
  ∃ (ms : List MT) (us : List Ty), (∀ m ∈ ms, Has P m) ∧
    Prelude.operandTypes n (ms.map Prelude.actualType) = some us ∧ xs = us.map XArg.ty

/-- A prelude call's generic list: the written one, or for a window or
exchange function the types its operands supply. -/
def PreludeArgs (P : Ty → Prop) (sc : NameScope) (pt : Point) (c : CallW) (n : String)
    (xs : List XArg) (φ : List FnTy) : Prop :=
  ((expandArgs sc pt c.site c.targs).1 = some xs ∧ writtenFns sc pt c.site c.targs = some φ) ∨
    (OperandArgs P n xs ∧ φ = [])

/-- Read the selected signature or construction at this occurrence.
Only operations and inferred prelude arguments need the final table of
local types. -/
def CallFacts (P : Ty → Prop) (sc : NameScope) (inv : Inventory) (last : TCtx)
    (pt : Point) (c : CallW) : Option CalleeIs → Prop
  | some (.op name) =>
    ∀ xs, (expandArgs sc pt c.site c.targs).1 = some xs →
      ∀ ts, operationTypes name xs = some ts → ∀ us, operandTypes last pt c = some us →
      (∀ u ∈ us, P u) → ∀ ctx t, opRowType inv ctx name ts us = some t → P t
  | some (.construct id _) => Constructed P sc inv pt c id
  | some (.prelude n) =>
    ∀ sig, sc.l3.prelSig n = some sig → ∀ xs φ, PreludeArgs P sc pt c n xs φ →
      kindsAgree (expandParams (preludeScope n sig) (preludeScope n sig).d.header.generics) xs = true →
        Results P (sig.results.map fun x =>
          (paramMT (preludeScope n sig) x).subst (XArg.types xs) (XArg.consts xs) φ)
  | some (.source m f d) =>
    Supplied P sc pt c (NameScope.of sc.pr sc.l3 sc.p m f d) d.header.results
  | some (.formal g) =>
    ∀ sig, g.fnSig = some sig → ∀ x ∈ sig.results, Has P (paramMT sc x)
  | some (.member r iface _) =>
    ∀ mem ∈ iface.members, ∀ i g, memberApp sc r c = .ok (i, g) →
      ∀ dst, scopeOf sc r iface = some dst → ∀ x ∈ mem.sig.results,
        Has P ((paramMT dst x).subst
          ((g.binders.filter Modules.isTypeId).map fun b => Ty.param (typeParamIndex sc.d b))
          ((g.binders.filter (!Modules.isTypeId ·)).map fun b => CArg.param (constParamIndex sc.d b)) [])
  | none => True

private theorem member {r iface name}
    (source : CallFacts P cx.sc cx.inv last pt c (some (.member r iface name))) :
    Returns (memberCall cx pt c r iface name) (WhenSome fun sig => Results P sig.results) := by
  unfold memberCall
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  rename_i mem hm
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  · rename_i i g dst app scopedAt
    refine returnsPure ?_
    intro m h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact source mem (List.mem_of_find?_eq_some hm) i g (memberOk app) dst scopedAt x hx
  · exact returnsPure True.intro

private theorem formal {g}
    (source : CallFacts P cx.sc cx.inv last pt c (some (.formal g))) :
    Results P (formalSig cx g).results := by
  unfold formalSig
  split
  · rename_i sig get
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact source sig get x hx
  · exact fun _ h => nomatch h

private theorem suppliedBy {dst : NameScope} {rs : List Param} {xs : List XArg} {φ : List FnTy}
    (sig : ∀ x ∈ rs, modes dst inv (paramMT dst x)) (ok : ∀ x ∈ xs, Fits sc inv x)
    (agree : kindsAgree (expandParams dst dst.d.header.generics) xs = true)
    (fns : ∀ g ∈ φ, FnType inv (boundsOf sc sc.d) (ncOf sc) g) :
    Results (domain sc inv) (rs.map fun x => (paramMT dst x).subst (XArg.types xs) (XArg.consts xs) φ) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact instantiate (sig x hx) agree ok fns

private theorem supplied {dst : NameScope} {rs : List Param}
    (sig : ∀ x ∈ rs, modes dst inv (paramMT dst x))
    (ok : arguments sc inv pt c.site c.targs) :
    Supplied (domain sc inv) sc pt c dst rs :=
  fun _ read agree _ fns => suppliedBy sig (fitsOf ok read) agree (fnsOf ok read fns).1

/-- A direct window or exchange call takes its arguments from operand
types: an operand's type, a window's element or a cell's window element. -/
theorem headShape {w e : Ty} (h : winElem w = some e) : ∃ id rest cs fs, w = .named id (e :: rest) cs fs := by
  unfold winElem at h
  split at h
  · cases h
    first
      | exact ⟨_, _, _, _, rfl⟩
      | exact ⟨_, _, _, _, by assumption⟩
  · cases h

theorem contentShape {w e : Ty} (h : boxContent w = some e) : ∃ id rest cs fs, w = .named id (e :: rest) cs fs := by
  unfold boxContent at h
  split at h
  · cases h
    first
      | exact ⟨_, _, _, _, rfl⟩
      | exact ⟨_, _, _, _, by assumption⟩
  · cases h

private theorem firstArgument {w e : Ty}
    (first : ∀ {id u ts cs fs}, P (.named id (u :: ts) cs fs) → P u)
    (h : ∃ id rest cs fs, w = .named id (e :: rest) cs fs) (hw : P w) : P e := by
  obtain ⟨id, rest, cs, fs, rfl⟩ := h
  exact first hw

set_option maxHeartbeats 800000 in
/-- The operands' types give every argument, so a property of theirs that
passes to the first argument of a nominal holds of each. -/
theorem operandTypesIn {name : String} {ts us : List Ty}
    (first : ∀ {id u ts cs fs}, P (.named id (u :: ts) cs fs) → P u)
    (h : Prelude.operandTypes name ts = some us) (valid : ∀ t ∈ ts, P t) :
    ∀ u ∈ us, P u := by
  unfold Prelude.operandTypes at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, rest⟩ := h
  have hwd : P w := by
    cases ts with
    | nil => cases hw
    | cons x tl =>
      cases hw
      exact valid _ List.mem_cons_self
  have last {x : Ty} (hx : ts.getLast? = some x) : P x := by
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
           | exact firstArgument first (headShape hx) hwd
           | exact last hx)
    | (obtain ⟨b, hb, x, hx, rfl⟩ := rest
       obtain rfl := List.mem_singleton.mp hu
       exact firstArgument first (headShape hx) (firstArgument first (contentShape hb) hwd))

/-- Arguments the operands supply lie in the caller's domain, a run's
included, as its operand's type does. -/
private theorem inferredFits {n : String} {ms : List MT} {us : List Ty}
    (has : ∀ m ∈ ms, Has (domain sc inv) m)
    (ops : Prelude.operandTypes n (ms.map Prelude.actualType) = some us) :
    ∀ x ∈ us.map XArg.ty, Fits sc inv x := by
  have valid : ∀ t ∈ ms.map Prelude.actualType, domain sc inv t := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    have h := has m hm
    cases m with
    | owned u => exact h
    | ref k =>
      cases k with
      | one u => exact h
      | run p u => exact ArgumentType.run.mpr h
    | unread _ => exact ArgumentType.unit
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  refine operandTypesIn (fun hw => ?_) ops valid u hu
  exact ⟨(applied_named.mp hw.1).2.1 _ List.mem_cons_self, (scoped_named.mp hw.2).1 _ List.mem_cons_self⟩

set_option maxHeartbeats 800000 in
/-- Each argument the operands supply is an operand's own type or an
element of one. Only an exchange, the release of an empty window, an
append and a split can take a run from an operand [OP-10, OP-11]. -/
theorem inferredTypes (first : ∀ {id u ts cs fs}, P (.named id (u :: ts) cs fs) → P u)
    {n : String} {ms : List MT} {us : List Ty} (has : ∀ m ∈ ms, Has P m)
    (ops : Prelude.operandTypes n (ms.map Prelude.actualType) = some us) :
    (n == "swap" || n == "free_empty" || n == "append" || n == "split_off") = true ∨
      ∀ u ∈ us, P u := by
  by_cases four : (n == "swap" || n == "free_empty" || n == "append" || n == "split_off") = true
  · exact Or.inl four
  refine Or.inr ?_
  have own {w a : Ty} (hw : w ∈ ms.map Prelude.actualType)
      (shape : ∃ id rest cs fs, w = .named id (a :: rest) cs fs) : P w ∧ P a := by
    obtain ⟨id, rest, cs, fs, eq⟩ := shape
    have pw : P w := by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
      have h := has m hm
      cases m with
      | owned t => exact h
      | ref k =>
        cases k with
        | one t => exact h
        | run p t => simp [Prelude.actualType] at eq
      | unread _ => simp [Prelude.actualType] at eq
    refine ⟨pw, ?_⟩
    rw [eq] at pw
    exact first pw
  unfold Prelude.operandTypes at ops
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ops
  obtain ⟨w, hw, rest⟩ := ops
  have wmem : w ∈ ms.map Prelude.actualType := by
    cases e : ms.map Prelude.actualType with
    | nil => rw [e] at hw; cases hw
    | cons x tl =>
      rw [e] at hw
      cases hw
      exact List.mem_cons_self
  revert rest
  split
  · rename_i c
    intro _
    simp only [Bool.or_eq_true, beq_iff_eq] at c
    rcases c with rfl | rfl <;> exact (four (by decide)).elim
  split
  · rename_i c
    intro _
    simp only [Bool.or_eq_true, beq_iff_eq] at c
    rcases c with rfl | rfl <;> exact (four (by decide)).elim
  split
  · intro rest
    try simp only [Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at rest
    obtain ⟨b, hb, e, he, rfl⟩ := rest
    have pb := (own wmem (contentShape hb)).2
    obtain ⟨id, rest, cs, fs, eq⟩ := headShape he
    rw [eq] at pb
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact first pb
  · intro rest
    try simp only [Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at rest
    obtain ⟨x, hx, rfl⟩ := rest
    have both := own wmem (headShape hx)
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact both.1
    · obtain rfl := List.mem_singleton.mp hu
      exact both.2

/-- The declaration supplies every callee but an operation and a prelude
function, whose results come from their own tables. -/
theorem CallSource.factsOf (h : CallSource sc inv pt c)
    (op : ∀ name, resolved sc inv pt c = some (.op name) →
      CallFacts (domain sc inv) sc inv last pt c (some (.op name)))
    (prel : ∀ name, resolved sc inv pt c = some (.prelude name) →
      CallFacts (domain sc inv) sc inv last pt c (some (.prelude name))) :
    CallFacts (domain sc inv) sc inv last pt c (resolved sc inv pt c) := by
  have sig := h.results
  cases get : resolved sc inv pt c with
  | none => trivial
  | some target =>
    rw [get] at sig
    cases target with
    | op name => exact op name get
    | prelude name => exact prel name get
    | construct id v =>
      intro d found args read hdr known fault φ fns
      obtain ⟨fnsOk, len⟩ := fnsOf h.bare read fns
      have ok := projection (fitsOf h.bare read) fnsOk
      have counts := h.arity id d hdr found known
      rw [faultFree fault, (actualCounts args).1, (actualCounts args).2, ← len] at counts
      exact ArgumentType.named ⟨d, found, counts.1, .inl counts.2.1, counts.2.2⟩ ok.types ok.consts fnsOk
    | source m f d =>
      exact supplied (dst := NameScope.of sc.pr sc.l3 sc.p m f d) (rs := d.header.results) sig h.params
    | formal | member => exact sig

theorem CallSource.facts (h : CallSource sc inv pt c) (decls : Declarations inv)
    (prelude : PreludeSignatureTypes) :
    CallFacts (domain sc inv) sc inv last pt c (resolved sc inv pt c) := by
  refine h.factsOf (fun name _ => ?_) (fun n _ => ?_)
  · intro xs read ts written us _ vals ctx t result
    exact RootRows.operation argumentBuilders decls.1 result
      (fun u ht => (projection (φ := []) (fitsOf h.params read) (by simp)).types u (opTypes written u ht)) vals
  · intro ps given xs φ args agree
    have types := prelude inv decls.1 n ps given
    have results : ∀ x ∈ ps.results, modes (preludeScope n ps) inv (paramMT (preludeScope n ps) x) :=
      fun x hx => signatureMode types x (List.mem_append_right _ hx)
    rcases args with ⟨read, fns⟩ | ⟨⟨ms, us, has, ops, rfl⟩, rfl⟩
    · exact supplied results h.params xs read agree φ fns
    · exact suppliedBy results (inferredFits has ops) agree (by simp)

def CallResult (P : Ty → Prop) (out : Option (List MT) × Bool) :=
  WhenSome (Results P) out.1

private theorem resultOne {m : MT} (h : Has P m) : Results P [m] := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact h

/-- Each operand type is an owned atom type at the same point, for the
atom's result does not depend on typing's state. -/
private theorem operands (rules : Rules cx.inv P) (locals : Valid P cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSource P cx.sc pt x.2) {us : List Ty}
    (ops : operandTypes cx pt c = some us) : ∀ u ∈ us, P u := by
  intro u hu
  unfold operandTypes at ops
  obtain ⟨x, hx, get⟩ := mapM_mem ops u hu
  try dsimp only at get
  have h : WhenSome (Has P) (Id.run ((atomTy cx pt x.2).run {})).1 :=
    (atom rules locals (atoms x hx)).run {}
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
    | unread _ => simp [MT.ownedTy?] at get

set_option maxHeartbeats 1600000 in
/-- The generic arguments a prelude call's operands supply come from the
operands' types [OP-10, OP-11]. -/
private theorem inferred {n : String} (rules : Rules cx.inv P) (locals : Valid P cx.locals)
    (atoms : ∀ x ∈ c.args, AtomSource P cx.sc pt x.2) :
    Returns (Prelude.inferredArgs cx pt c n) (WhenSome (OperandArgs P n)) := by
  unfold Prelude.inferredArgs
  try dsimp only
  split
  · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
  try dsimp only
  refine returnsBind (returnsLoop (P := fun (st : List Ty × Bool) =>
    ∃ ms : List MT, (∀ m ∈ ms, Has P m) ∧ st.1 = ms.map Prelude.actualType) ?_ ?_) ?_
  · exact ⟨[], by simp, rfl⟩
  · rintro ⟨_, a⟩ ha ⟨ts, typed⟩ ⟨ms, has, eq⟩
    try dsimp only
    refine returnsBind (atom rules locals (atoms _ ha)) fun out h => ?_
    cases out with
    | none => exact returnsPure ⟨ms, has, eq⟩
    | some m =>
      have grown : ∃ ms' : List MT, (∀ m' ∈ ms', Has P m') ∧
          ts ++ [Prelude.actualType m] = ms'.map Prelude.actualType := by
        have eq' : ts = ms.map Prelude.actualType := eq
        refine ⟨ms ++ [m], ?_, by rw [eq', List.map_append, List.map_singleton]⟩
        intro m' hm'
        rcases List.mem_append.mp hm' with old | new
        · exact has m' old
        · obtain rfl := List.mem_singleton.mp new
          exact h
      cases m with
      | unread _ => exact returnsPure ⟨ms, has, eq⟩
      | owned _ => exact returnsPure grown
      | ref _ => exact returnsPure grown
  · rintro ⟨ts, typed⟩ ⟨ms, has, eq⟩
    have fit : WhenSome (OperandArgs P n)
        ((Prelude.operandTypes n ts).map fun xs => xs.map XArg.ty) := by
      cases h : Prelude.operandTypes n ts with
      | none => exact True.intro
      | some us =>
        have eq' : ts = ms.map Prelude.actualType := eq
        show OperandArgs P n (us.map XArg.ty)
        refine ⟨ms, us, has, ?_, rfl⟩
        rw [← eq']
        exact h
    repeat' first
      | exact fit
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact True.intro
      | dsimp only
      | split

/-- A prelude call's generic arguments are written, or supplied by its
operands, and agree with the header [FN-2]. -/
private theorem callArgs {n : String} {ps : List XParam} (rules : Rules cx.inv P)
    (locals : Valid P cx.locals) (atoms : ∀ x ∈ c.args, AtomSource P cx.sc pt x.2) :
    Returns (Prelude.callArgs cx pt c n ps)
      (WhenSome fun r => PreludeArgs P cx.sc pt c n r.1 r.2 ∧ kindsAgree ps r.1 = true) := by
  unfold Prelude.callArgs
  split
  · refine returnsBind (inferred rules locals atoms) fun out ha => ?_
    cases out with
    | none =>
      try dsimp only
      exact returnsPure True.intro
    | some xs =>
      try dsimp only
      split
      · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
      · rename_i agree
        exact returnsAfter fun _ => returnsPure ⟨Or.inr ⟨ha, rfl⟩, by simp at agree; exact agree⟩
  · unfold Prelude.writtenArgs
    split
    · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
    rename_i agree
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
        exact returnsPure ⟨Or.inl ⟨read, fns⟩, kindsAgree_of read agree⟩

set_option maxHeartbeats 1600000 in
private theorem call (rules : Rules cx.inv P) (ext : Extends cx last)
    (locals : Valid P cx.locals)
    (sig : CallFacts P cx.sc cx.inv last pt c (resolved cx.sc cx.inv pt c))
    (atoms : ∀ x ∈ c.args, AtomSource P cx.sc pt x.2) :
    Returns (callTy cx pt c) (CallResult P) := by
  unfold callTy
  refine returnsBind resolve fun target eq => ?_
  rw [← eq] at sig
  cases target with
  | none => exact returnsAfter fun _ => returnsPure True.intro
  | some target =>
    cases target with
    | construct id v =>
      refine returnsBind (construction sig) fun r hr => returnsPure ?_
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
          change WhenSome (Results P) ((opRowType cx.inv cx.bounds name targs us).map fun u => [MT.owned u])
          cases get : opRowType cx.inv cx.bounds name targs us with
          | none => exact True.intro
          | some t =>
            exact resultOne (sig xs read targs written us (ext.operands ops)
              (operands rules locals atoms ops) _ t get)
    | member r iface name =>
      refine returnsBind (member sig) fun result ok => ?_
      cases result with
      | none => exact returnsAfter fun _ => returnsPure True.intro
      | some s =>
        repeat' first
          | exact ok
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | dsimp only
          | split
    | formal g =>
      have result := formal (c := c) sig
      repeat' first
        | exact result
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | dsimp only
        | split
    | prelude n =>
      dsimp only
      split
      · rename_i f get
        have given : cx.sc.l3.prelSig n = some f.header := by
          show Prelude.signature n = some f.header
          simp [Prelude.signature, get]
        split
        · exact returnsAfter fun _ => returnsPure True.intro
        refine returnsBind (callArgs rules locals atoms) fun out ha => ?_
        cases out with
        | none => exact returnsPure True.intro
        | some r =>
          obtain ⟨xs, φ⟩ := r
          exact returnsAfter fun _ => returnsPure (sig f.header given xs φ ha.1 ha.2)
      · exact returnsAfter fun _ => returnsPure True.intro
    | source m f d =>
      dsimp only
      split
      · exact returnsAfter fun _ => returnsPure True.intro
      split
      · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure True.intro
      rename_i agree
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
          exact returnsAfter fun _ => returnsPure
            (sig xs read (kindsAgree_of read agree) φ fns)

structure ExprSource (P : Ty → Prop) (sc : NameScope) (inv : Inventory) (last : TCtx)
    (pt : Point) (e : ExprW) : Prop where
  atoms : ∀ a ∈ e.atoms, AtomSource P sc pt a
  callee : ∀ c, e = .call c → CallFacts P sc inv last pt c (resolved sc inv pt c)
  binary : ∀ op l r site, e = .infix op l r site → ∀ x y,
    ((atomTy last pt l).run {}).1 = some (.owned x) →
    ((atomTy last pt r).run {}).1 = some (.owned y) →
    P x → P y → ∀ ctx t, opRowType inv ctx op [] [x, y] = some t → P t

private theorem atLast {a : AtomW} (ext : Extends cx last)
    (valid : Returns (atomTy cx pt a) (WhenSome (Has P))) :
    Returns (atomTy cx pt a) (fun m => WhenSome (Has P) m ∧
      ∀ t, m = some (.owned t) → ((atomTy last pt a).run {}).1 = some (.owned t)) := by
  refine ⟨fun st => ⟨valid.run st, ?_⟩⟩
  intro t get
  rw [TypingState.atomResult] at get
  exact ext.atom get

private theorem callExpr (rules : Rules cx.inv P) (ext : Extends cx last)
    (locals : Valid P cx.locals) (source : ExprSource P cx.sc cx.inv last pt (.call c)) :
    Returns (callTy cx pt c) (CallResult P) :=
  call rules ext locals (source.callee c rfl)
    fun x hx => source.atoms x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem expression {e : ExprW} (rules : Rules cx.inv P) (ext : Extends cx last)
    (locals : Valid P cx.locals) (source : ExprSource P cx.sc cx.inv last pt e) :
    Returns (exprTy cx pt e) (WhenSome (Has P)) := by
  cases e with
  | atom a => exact atom rules locals (source.atoms a List.mem_cons_self)
  | call c =>
    rw [exprTy]
    refine returnsBind (callExpr rules ext locals source) ?_
    rintro ⟨out, flag⟩ ok
    dsimp only
    split
    · exact returnsPure (ok _ List.mem_cons_self)
    · exact returnsPure True.intro
  | «infix» op l r site =>
    rw [exprTy]
    have hl := source.atoms l List.mem_cons_self
    have hr := source.atoms r (List.mem_cons_of_mem _ List.mem_cons_self)
    refine returnsBind (atLast ext (atom rules locals hl)) fun a left =>
      returnsBind (atLast ext (atom rules locals hr)) fun b right => ?_
    split
    · rename_i x y
      split
      · exact returnsAfter fun _ => returnsPure True.intro
      · refine returnsPure ?_
        cases get : opRowType cx.inv cx.bounds op [] [x, y] with
        | none => exact True.intro
        | some t =>
          exact source.binary _ _ _ _ rfl x y (left.2 x rfl) (right.2 y rfl) left.1 right.1 _ t get
    · exact returnsPure True.intro

private theorem binderList {xs : List String} (rules : Rules cx.inv P)
    (ext : Extends cx last) (locals : Valid P cx.locals)
    (source : ExprSource P cx.sc cx.inv last pt (.call c)) :
    Returns (binderListTy cx pt xs c) (Results P) := by
  unfold binderListTy
  refine returnsBind (callExpr rules ext locals source) ?_
  rintro ⟨out, flag⟩ valid
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact valid
    | exact fun _ h => nomatch h
    | dsimp only
    | split

/-! ## Local binders -/

private theorem noLocals : Valid P [] := fun _ h => nomatch h

private theorem operand {id site mt} (ok : PlaceMode P mt) :
    Returns (destructureOperand id site mt) (WhenSome P) := by
  unfold destructureOperand
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact ok
    | exact True.intro
    | dsimp only
    | split

private theorem destructure {i scope site q binds rest src}
    (rules : Rules cx.inv P) (locals : Valid P cx.locals)
    (roots : Roots P cx.sc (some i) src) :
    Returns (destrTy cx i scope site q binds rest src) (Valid P) := by
  unfold destrTy
  refine returnsBind (place rules roots locals) fun start good => ?_
  repeat' first
    | dsimp only [WhenSome] at good
    | with_reducible refine returnsBind (operand good) (fun ty valid => ?_)
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact noLocals
    | dsimp only
    | split
  intro x hx
  obtain ⟨⟨fld, name⟩, _, selected⟩ := List.mem_filterMap.mp hx
  obtain ⟨⟨ft, ro, owner⟩, get, rfl⟩ := Option.map_eq_some_iff.mp selected
  exact fieldHas (rules.field (by assumption) get)

private theorem returnsIf {p : Prop} [Decidable p] {yes no : TM α} {P : α → Prop}
    (left : Returns yes P) (right : Returns no P) : Returns (if p then yes else no) P := by
  split <;> assumption

/-- The type a match selects by is its scrutinee's or that one's referent. -/
theorem selectionHas {P : Ty → Prop} {inv : Inventory} {e : Modules.ExprW} {m : Option MT} {t : Ty} {through : Bool}
    (h : WhenSome (Has P) m) (eq : m.bind (selection inv e) = some (t, through)) : P t := by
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

private theorem atomicValid {i scope} {hs : List Modules.HandleW}
    (rules : Rules cx.inv P) (ext : Extends cx last) (locals : Valid P cx.locals)
    (source : ∀ h ∈ hs, ExprSource P cx.sc cx.inv last (some i) (.atom (.borrow h.source))) :
    Returns (atomicTy cx i scope hs) (Valid P) := by
  induction hs with
  | nil => rw [atomicTy]; exact returnsPure (fun _ h => nomatch h)
  | cons h hs ih =>
    rw [atomicTy]
    refine returnsBind (expression rules ext locals (source h List.mem_cons_self)) fun m ok =>
      returnsBind (ih fun a ha => source a (List.mem_cons_of_mem _ ha)) fun rest valid => ?_
    split
    · rename_i t eq
      obtain ⟨n, rfl⟩ := atomicState_source eq
      have state : P t := rules.first ok
      refine returnsPure fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state
      · exact valid x hx
    · exact returnsPure valid

set_option maxHeartbeats 1100000 in
private theorem matchArms {i scope e arms}
    (rules : Rules cx.inv P) (ext : Extends cx last)
    (locals : Valid P cx.locals) (source : ExprSource P cx.sc cx.inv last (some i) e) :
    Returns (matchTy cx i scope e arms) (Valid P) := by
  unfold matchTy
  try simp only [bind_pure]
  refine returnsBind (expression rules ext locals source) fun out good => ?_
  split
  · rename_i t through eq
    have ht : P t := selectionHas good eq
    try dsimp only
    refine returnsIf (returnsAfter fun _ => ?_) ?_
    all_goals
      refine returnsLoop (P := Valid P) noLocals ?_
      intro a _ prior ok
      try dsimp only
      cases a.head with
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
              exact returnsPure (valid.append (Valid.one (armHas (fieldHas (rules.field ht get)) through)))
            · exact returnsAfter fun _ => returnsPure valid
        · exact returnsPure ok
      | _ =>
        repeat' first
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | exact ok
          | dsimp only
          | split
  · exact returnsAfter fun _ => returnsPure noLocals

private theorem listed {xs : List String} {ms : List MT} {pt : Point} {scope}
    (ok : Results P ms) : Valid P ((xs.zip ms).map fun (x, mt) =>
      ((x, pt, .block scope), ({ mt } : LocalTy))) := by
  intro y hy
  obtain ⟨⟨x, m⟩, hm, rfl⟩ := List.mem_map.mp hy
  exact ok m (List.of_mem_zip hm).2

/-- Inputs are indexed by the written statement. The proof uses them
twice, first for the left-to-right walk and again at its final context. -/
structure Inputs (P : Ty → Prop) (sc : NameScope) (inv : Inventory) (last : TCtx) : Prop where
  header : ∀ x ∈ sc.d.header.params ++ sc.d.header.results, Has P (paramMT sc x)
  expr : ∀ i s, (i, s) ∈ indexed sc.d.stmts → ∀ e ∈ s.exprs,
    last.sc = sc ∧ last.inv = inv → ExprSource P sc inv last (some i) e
  destr : ∀ i s, (i, s) ∈ indexed sc.d.stmts → ∀ q bare bs rest src moved,
    s.kind = .letDestr q bare bs rest src moved → Roots P sc (some i) src

abbrev Pending := List (List Nat × String × Point × List Nat)

/-- Local facts are needed only along walks that can end at the
chosen final table. Appending bindings preserves this implication
backwards, including when a give delivers to an earlier binder. -/
def Good (P : Ty → Prop) (sc : NameScope) (inv : Inventory) (last cx : TCtx) : Prop :=
  cx.sc = sc ∧ cx.inv = inv ∧ cx.bounds = boundsOf sc sc.d ∧
    (Extends cx last → Valid P cx.locals)

private theorem initial (h : Inputs P sc inv last) : Good P sc inv last (TCtx.of sc inv) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro _ x hx
  change x ∈ headerTy sc at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact h.header p (List.mem_append_left _ hp)

private theorem bodyLoop {f : Nat × StmtW → TCtx × Pending → TM (ForInStep (TCtx × Pending))}
    (h : Inputs P sc inv last)
    (step : ∀ i s, (i, s) ∈ indexed sc.d.stmts → ∀ ls p,
      let cx : TCtx := ⟨sc, inv, boundsOf sc sc.d, ls⟩
      (Extends cx last → Valid P ls) →
      Returns (f (i, s) (cx, p)) (Next fun acc => Good P sc inv last acc.1)) :
    Returns (forIn (indexed sc.d.stmts) (TCtx.of sc inv, []) f)
      (fun acc => Good P sc inv last acc.1) := by
  refine returnsLoop (initial h) ?_
  rintro ⟨i, s⟩ hi ⟨⟨sc', inv', b, ls⟩, p⟩ good
  change sc' = sc ∧ inv' = inv ∧ b = boundsOf sc sc.d ∧ _ at good
  obtain ⟨rfl, rfl, rfl, valid⟩ := good
  exact step i s hi ls p valid

private theorem ifExtended {m : TM α} {Q : α → Prop}
    (ok : Extends cx last → Returns m Q) :
    Returns m (fun x => Extends cx last → Q x) :=
  ⟨fun st ext => (ok ext).run st⟩

private theorem added {ls : Locals}
    (ok : Extends cx last → Valid P cx.locals) (new : Extends cx last → Valid P ls) :
    Extends { cx with locals := cx.locals ++ ls } last → Valid P (cx.locals ++ ls) :=
  fun ext => (ok ext.before).append (new ext.before)

set_option maxHeartbeats 2200000 in
private theorem body (rules : Rules inv P) (h : Inputs P sc inv last) :
    Returns (bodyTy (TCtx.of sc inv)) (Good P sc inv last) := by
  unfold bodyTy
  refine returnsBind (bodyLoop h ?_) ?_
  · intro i s mem ls p
    let cx : TCtx := ⟨sc, inv, boundsOf sc sc.d, ls⟩
    try dsimp only
    intro ok
    have expressions := h.expr i s mem
    unfold Modules.StmtW.exprs at expressions
    try dsimp only
    refine returnsAfter fun _ => ?_
    cases k : s.kind <;> rw [k] at expressions
    case letE x e =>
      refine returnsBind (ifExtended fun ext => expression (cx := cx) rules ext (ok ext)
        (expressions e List.mem_cons_self ext.context)) ?_
      rintro (_ | mt) valid
      · exact returnsPure ⟨rfl, rfl, rfl, ok⟩
      · exact returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok fun ext => Valid.one (valid ext)⟩
    case letProp x e =>
      refine returnsBind (ifExtended fun ext => expression (cx := cx) rules ext (ok ext)
        (expressions e List.mem_cons_self ext.context)) ?_
      intro m valid
      split
      · exact returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok fun ext => Valid.one (rules.first (valid ext))⟩
      · exact returnsPure ⟨rfl, rfl, rfl, ok⟩
    case give e =>
      refine returnsBind (ifExtended fun ext => expression (cx := cx) rules ext (ok ext)
        (expressions e List.mem_cons_self ext.context)) ?_
      rintro (_ | mt) valid
      all_goals repeat' first
        | exact returnsPure ⟨rfl, rfl, rfl, ok⟩
        | exact returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok fun ext => Valid.one (valid ext)⟩
        | dsimp only
        | split
    case letDestr q bare bs rest src moved =>
      have source := h.destr i s mem q bare bs rest src moved k
      exact returnsBind (ifExtended fun ext => destructure (cx := cx) rules (ok ext) source)
        fun _ valid => returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok valid⟩
    case atomicS hs inner =>
      exact returnsBind (ifExtended fun ext => atomicValid (cx := cx) rules ext (ok ext)
        fun a ha => expressions _ (List.mem_map.mpr ⟨a, ha, rfl⟩) ext.context)
        fun _ valid => returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok valid⟩
    case matchS e arms =>
      exact returnsBind (ifExtended fun ext => matchArms (cx := cx) rules ext (ok ext)
        (expressions e List.mem_cons_self ext.context)) fun _ valid =>
          returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok valid⟩
    case letList xs c =>
      exact returnsBind (ifExtended fun ext => binderList (cx := cx) rules ext (ok ext)
        (expressions (.call c) List.mem_cons_self ext.context)) fun _ valid =>
          returnsPure ⟨rfl, rfl, rfl, added (cx := cx) ok fun ext => listed (valid ext)⟩
    all_goals repeat' first
      | with_reducible refine returnsYield ?_
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact And.intro rfl ⟨rfl, rfl, ok⟩
      | exact And.intro rfl ⟨rfl, rfl, added (cx := cx) ok fun _ => Valid.one rules.u64⟩
      | dsimp only [Next, Good]
      | split
  · rintro ⟨cx, _⟩ good
    exact returnsPure good

/-! ## All values, including intermediate operands -/

theorem indexedMem {xs : List α} {i : Nat} {a : α} (get : xs[i]? = some a) :
    (i, a) ∈ indexed xs := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp get
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp [indexed, lt], ?_⟩
  simp [indexed, List.getElem_zip]

private theorem fnPlace (h : Inputs P cx.sc cx.inv cx) (locals : Valid P cx.locals)
    {site} (mem : (t, site) ∈ fnPlaces cx) : P t := by
  rw [fnPlaces, List.mem_append] at mem
  rcases mem with param | loc
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp param
    have valid := h.header x (List.mem_append_right _ hx)
    cases eq : paramMT cx.sc x <;> rw [eq] at valid e <;> cases e
    exact valid
  · obtain ⟨⟨⟨n, point, key⟩, lt⟩, hlt, e⟩ := List.mem_filterMap.mp loc
    have valid : Has P lt.mt := locals _ hlt
    dsimp only at e
    cases eq : lt.mt <;> rw [eq] at valid e <;> cases point <;> cases e <;> exact valid

private theorem valuesAt (rules : Rules cx.inv P)
    (h : Inputs P cx.sc cx.inv cx) (locals : Valid P cx.locals)
    (value : ValueType cx t) : P t := by
  rcases value with ⟨site, place⟩ | ⟨i, stmt, get, what⟩
  · exact fnPlace h locals place
  have source := fun e he => h.expr i stmt (indexedMem get) e he ⟨rfl, rfl⟩
  rcases what with ⟨e, he, val | ⟨a, ha, val⟩⟩ | ⟨c, hc, rs, val, hm⟩
  · have ok := (expression rules (.refl cx) locals (source e he)).run {}
    change ((exprTy cx (some i) e).run {}).1 = _ at val
    rw [val] at ok
    exact ok
  · have ok := (atom rules locals ((source e he).atoms a ha)).run {}
    change ((atomTy cx (some i) a).run {}).1 = _ at val
    rw [val] at ok
    exact ok
  · have ok := (callExpr rules (.refl cx) locals (source _ ((TypingState.call_iff stmt c).mp hc))).run {}
    change ((callTy cx (some i) c).run {}).1.1 = _ at val
    unfold CallResult at ok
    rw [val] at ok
    exact ok _ hm

theorem values (rules : Rules inv P) (h : Inputs P sc inv (typeDecl sc inv).2) :
    ∀ t, ValueType (typeDecl sc inv).2 t → P t := by
  have ok : Good P sc inv (typeDecl sc inv).2 (typeDecl sc inv).2 :=
    (body rules h).run ((headerFaults (TCtx.of sc inv)).run {}).2
  generalize (typeDecl sc inv).2 = cx at ok h ⊢
  obtain ⟨rfl, rfl, _, locals⟩ := ok
  intro t value
  exact valuesAt rules h (locals (.refl cx)) value

private theorem WhenSome.mono {Q Q' : α → Prop} {o : Option α} (h : WhenSome Q o)
    (imp : ∀ x, Q x → Q' x) : WhenSome Q' o := by
  cases o with
  | none => exact True.intro
  | some x => exact imp x h

/-- The generic arguments of a written prelude call, read with the final
table of local types. -/
theorem suppliedArguments (rules : Rules inv P) (h : Inputs P sc inv (typeDecl sc inv).2)
    {j : Nat} {n : String} {ps : List XParam} (written : (j, c) ∈ sc.d.writtenCalls) :
    Returns (Prelude.callArgs (typeDecl sc inv).2 (some j) c n ps)
      (WhenSome fun r => PreludeArgs P sc (some j) c n r.1 r.2) := by
  have ok : Good P sc inv (typeDecl sc inv).2 (typeDecl sc inv).2 :=
    (body rules h).run ((headerFaults (TCtx.of sc inv)).run {}).2
  generalize (typeDecl sc inv).2 = cx at ok h ⊢
  obtain ⟨rfl, rfl, _, locals⟩ := ok
  obtain ⟨⟨i, stmt⟩, hs, hc⟩ := List.mem_flatMap.mp written
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp hc
  cases eq
  have source := h.expr _ stmt hs _ ((TypingState.call_iff stmt _).mp mem) ⟨rfl, rfl⟩
  have args := callArgs (n := n) (ps := ps) rules (locals (.refl cx))
    fun x hx => source.atoms x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact ⟨fun st => (args.run st).mono fun _ r => r.1⟩

/-! ## The values TYPE-9 asks about -/

abbrev PlacedIn (P : Ty → Prop) (qs : List LocatedQuestion) : Prop :=
  ∀ x ∈ qs, ∀ u, x.1.placed = .value u → P u

theorem PlacedIn.append {P : Ty → Prop} {xs ys : List LocatedQuestion}
    (l : PlacedIn P xs) (r : PlacedIn P ys) : PlacedIn P (xs ++ ys) := fun x hx =>
  (List.mem_append.mp hx).elim (l x) (r x)

theorem PlacedIn.flatMap {P : Ty → Prop} {xs : List α} {f : α → List LocatedQuestion}
    (h : ∀ a ∈ xs, PlacedIn P (f a)) : PlacedIn P (xs.flatMap f) := fun x hx => by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem PlacedIn.sorted {P : Ty → Prop} {xs : List LocatedQuestion} (h : PlacedIn P xs) :
    PlacedIn P (inSourceOrder xs) := fun x hx => h x (List.mem_mergeSort.mp hx)

theorem ofIndexed {xs : List α} {k : Nat} {a : α} (h : (k, a) ∈ indexed xs) : a ∈ xs :=
  (List.of_mem_zip h).2

/-- The header list reorders its inputs and keeps their questions. -/
theorem PlacedIn.header {P : Ty → Prop} {qs : List LocatedQuestion}
    {raw : List (Option Nat × LocatedQuestion)} {members : List (Nat × LocatedQuestion)}
    (hq : PlacedIn P qs) (hr : PlacedIn P (raw.map Prod.snd)) (hm : PlacedIn P (members.map Prod.snd)) :
    PlacedIn P (headerQuestions qs raw members) := by
  intro x hx u eq
  simp only [headerQuestions, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨⟨k, y⟩, hy, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp (List.mem_mergeSort.mp hy) with m | f
    · exact hm _ (List.mem_map.mpr ⟨_, m, rfl⟩) u eq
    · obtain ⟨⟨owner, z⟩, hz, e⟩ := List.mem_filterMap.mp f
      cases owner <;> simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact hr _ (List.mem_map.mpr ⟨_, hz, rfl⟩) u eq
  · rcases List.mem_append.mp (List.mem_mergeSort.mp hx) with q | o
    · exact hq x q u eq
    · obtain ⟨⟨owner, z⟩, hz, e⟩ := List.mem_filterMap.mp o
      cases owner <;> simp at e
      subst e
      exact hr _ (List.mem_map.mpr ⟨_, hz, rfl⟩) u eq

/-- A binding keeps each question and changes only its site and origin. -/
theorem PlacedIn.bindings {P : Ty → Prop} {cx : TCtx} {S : PlaceTable} {i : Nat} {kind : Modules.StmtKind}
    {sub : Ty → Ty} {bindings : List LocatedQuestion} (h : PlacedIn P bindings) :
    PlacedIn P (bindingSites cx S i kind sub bindings) := by
  intro x hx u eq
  unfold bindingSites at hx
  repeat' split at hx
  all_goals first
    | exact h x hx u eq
    | (obtain ⟨⟨k, q, site⟩, hk, rfl⟩ := List.mem_map.mp hx
       revert eq
       try dsimp only
       split
       all_goals exact fun eq => h (q, site) (ofIndexed hk) u eq)

/-- What the questions of a declaration read at one typing context: every
type it reads there has `P`, and `P` carries to the parts of a type. -/
structure QuestionReads (P : Ty → Prop) (cx : TCtx) : Prop where
  parts : ∀ {t u : Ty} {s : ValuePlace}, P t → (u, s) ∈ placeStepTys cx.inv t → P u
  header : ∀ x ∈ cx.sc.d.header.params ++ cx.sc.d.header.results, Has P (paramMT cx.sc x)
  locals : Valid P cx.locals
  fields : ∀ f ∈ cx.sc.d.fields, P (elabTy! cx.sc none f.ty)
  raw : ∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges cx.sc id →
    ∀ u, q.placed = .value u → P u
  atoms : ∀ i s, (i, s) ∈ indexed cx.sc.d.stmts → ∀ e ∈ s.exprs, ∀ a ∈ e.atoms,
    WhenSome (Has P) (Id.run ((atomTy cx (some i) a).run {})).1
  exprs : ∀ i s, (i, s) ∈ indexed cx.sc.d.stmts → ∀ e ∈ s.exprs,
    WhenSome (Has P) (Id.run ((exprTy cx (some i) e).run {})).1
  calls : ∀ i s, (i, s) ∈ indexed cx.sc.d.stmts → ∀ c, ExprW.call c ∈ s.exprs →
    WhenSome (Results P) (Id.run ((callTy cx (some i) c).run {})).1.1
  destr : ∀ i s, (i, s) ∈ indexed cx.sc.d.stmts → ∀ q bare bs rest src,
    s.kind = .letDestr q bare bs rest src true →
      WhenSome (Has P) (Id.run ((atomTy cx (some i) (.move src)).run {})).1

private theorem partsPlaced {P : Ty → Prop} {inv : Inventory}
    (parts : ∀ {t u : Ty} {s : ValuePlace}, P t → (u, s) ∈ placeStepTys inv t → P u)
    {t : Ty} (h : P t) {locate : Nat → Ty → ValuePlace → Type9At × Site} :
    PlacedIn P (partQuestions inv t locate) := by
  intro x hx u eq
  obtain ⟨⟨j, v, s⟩, hv, rfl⟩ := List.mem_map.mp hx
  revert eq
  try dsimp only
  cases locate j v s
  intro eq
  first
    | (cases eq; exact parts h (ofIndexed hv))
    | (simp only [Placed.value.injEq] at eq; subst eq; exact parts h (ofIndexed hv))

private theorem ownedIn {P : Ty → Prop} {m : Option MT} {u : Ty} (hm : WhenSome (Has P) m)
    (hu : u ∈ ownedTypeOf m) : P u := by
  cases m with
  | none => simp [ownedTypeOf] at hu
  | some m =>
    cases m with
    | owned v =>
      simp only [ownedTypeOf, List.mem_singleton] at hu
      subst hu
      exact hm
    | ref k => simp [ownedTypeOf] at hu
    | unread _ => simp [ownedTypeOf] at hu

private theorem resultIn {P : Ty → Prop} {rs : Option (List MT)} {u : Ty}
    (hr : WhenSome (Results P) rs) (hu : u ∈ ownedResultTypes rs) : P u := by
  cases rs with
  | none => simp [ownedResultTypes] at hu
  | some ms =>
    obtain ⟨m, hm, e⟩ := List.mem_filterMap.mp hu
    have v := hr m hm
    cases m with
    | owned w =>
      cases e
      exact v
    | ref k => cases e
    | unread _ => cases e

/-- A moved operand asks about its own type at the destination. -/
private theorem movePlaced {P : Ty → Prop} {m : Option MT} {dest : ValuePlace} {site : Site}
    (hm : WhenSome (Has P) m) :
    PlacedIn P ((ownedTypeOf m).map fun t => (moveQuestion t dest, site)) := by
  intro x hx u eq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  cases eq
  exact ownedIn hm ht

/-- Another operand asks about the parts of its type. -/
private theorem otherPlaced {P : Ty → Prop} {inv : Inventory}
    (parts : ∀ {t u : Ty} {s : ValuePlace}, P t → (u, s) ∈ placeStepTys inv t → P u)
    {m : Option MT} {locate : Nat → Ty → ValuePlace → Type9At × Site} (hm : WhenSome (Has P) m) :
    PlacedIn P ((ownedTypeOf m).flatMap fun t => partQuestions inv t locate) := by
  intro x hx u eq
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  exact partsPlaced parts (ownedIn hm ht) x hx u eq

/-- Every value a TYPE-9 question of the declaration places has `P`:
fields, signature values, raw exchanges, bindings, moved and other
operands, their parts and the parts of call results. -/
theorem questionsIn {P : Ty → Prop} {cx : TCtx} (R : QuestionReads P cx) :
    ∀ x ∈ type9Questions cx.sc cx, ∀ u, x.1.placed = .value u → P u := by
  change PlacedIn P (type9Questions cx.sc cx)
  simp only [type9Questions, type9QuestionsIn, declarationQuestions]
  refine PlacedIn.append (PlacedIn.header (PlacedIn.append ?_ ?_) ?_ ?_) (PlacedIn.flatMap ?_)
  · refine PlacedIn.flatMap fun f hf => ?_
    have hv := R.fields f hf
    try dsimp only
    generalize elabTy! cx.sc none f.ty = v at hv ⊢
    intro x hx u eq
    split at hx
    · exact nomatch hx
    · obtain rfl := List.mem_singleton.mp hx
      cases eq
      exact hv
  · refine PlacedIn.flatMap fun ⟨j, x⟩ hjx => ?_
    have hx := R.header x (ofIndexed hjx)
    try dsimp only
    generalize paramMT cx.sc x = m at hx ⊢
    intro y hy u eq
    cases m with
    | owned t =>
      try dsimp only at hy
      split at hy
      · exact nomatch hy
      · obtain rfl := List.mem_singleton.mp hy
        cases eq
        exact hx
    | ref k => first | exact nomatch hy | simp at hy
    | unread _ => first | exact nomatch hy | simp at hy
  · intro y hy u eq
    obtain ⟨⟨o, z⟩, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨p, o', q', site⟩, hq, e⟩ := List.mem_filterMap.mp hz
    try dsimp only at e
    split at e
    · cases e
      exact R.raw _ _ _ _ hq u eq
    · cases e
  · intro y hy
    simp at hy
  · intro ⟨i, stmt⟩ hi
    have giveAt : ∀ e, stmt.kind = .give e →
        WhenSome (Has P) (Id.run ((exprTy cx (some i) e).run {})).1 :=
      fun e k => R.exprs i stmt hi e (by simp [Modules.StmtW.exprs, k])
    try dsimp only
    refine PlacedIn.sorted (PlacedIn.append (PlacedIn.append (PlacedIn.bindings ?_) ?_) ?_)
    · intro y hy u eq
      split at hy
      all_goals first
        | (simp at hy; done)
        | (obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
           have hv := ownedIn (giveAt _ (by assumption)) ht
           split at hy
           · exact nomatch hy
           · obtain rfl := List.mem_singleton.mp hy
             cases eq
             exact hv)
        | (obtain ⟨⟨⟨n, pt, key⟩, lt⟩, hl, hy⟩ := List.mem_flatMap.mp hy
           have hv : Has P lt.mt := R.locals _ hl
           try dsimp only at hy
           split at hy
           · exact nomatch hy
           · generalize lt.mt = m at hv hy
             cases m with
             | owned t =>
               try dsimp only at hy
               split at hy
               · exact nomatch hy
               · obtain rfl := List.mem_singleton.mp hy
                 cases eq
                 exact hv
             | ref k => first | exact nomatch hy | simp at hy
             | unread _ => first | exact nomatch hy | simp at hy)
    · intro y hy u eq
      obtain ⟨⟨o, z⟩, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨⟨p, o', q', site⟩, hq, e⟩ := List.mem_filterMap.mp hz
      try dsimp only at e
      split at e
      · cases e
        exact R.raw _ _ _ _ hq u eq
      · cases e
    · simp only [intermediateQuestions, exchangeOperand]
      intro y hy u eq
      split at hy
      · have hm : ∀ q b bs r p, stmt.kind = .letDestr q b bs r p true →
            WhenSome (Has P) (Id.run ((atomTy cx (some i) (.move p)).run {})).1 :=
          R.destr i stmt hi
        exact movePlaced (hm _ _ _ _ _ (by assumption)) y hy u eq
      · obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
        have atoms := R.atoms i stmt hi e he
        cases e with
        | atom a =>
          have hm := atoms a List.mem_cons_self
          try simp only at hy
          (cases a <;> (try simp only at hy) <;> first
                | exact movePlaced hm y hy u eq
                | exact otherPlaced R.parts hm y hy u eq)
        | «infix» op l r site =>
          try simp only at hy
          rcases List.mem_append.mp hy with hy | hy
          · rcases List.mem_append.mp hy with hy | hy
            · have hm := atoms l (by simp [Modules.ExprW.atoms])
              generalize l = a at hm hy
              (cases a <;> (try simp only at hy) <;> first
                | exact movePlaced hm y hy u eq
                | exact otherPlaced R.parts hm y hy u eq)
            · have hm := atoms r (by simp [Modules.ExprW.atoms])
              generalize r = a at hm hy
              (cases a <;> (try simp only at hy) <;> first
                | exact movePlaced hm y hy u eq
                | exact otherPlaced R.parts hm y hy u eq)
          · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
            exact partsPlaced R.parts (ownedIn (R.exprs i stmt hi _ he) ht) y hy u eq
        | call c =>
          try simp only at hy
          rcases List.mem_append.mp hy with hy | hy
          · rcases List.mem_append.mp hy with hy | hy
            · split at hy
              all_goals first
                | (simp at hy; done)
                | (split at hy
                   · exact nomatch hy
                   · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
                     cases eq
                     rw [Option.mem_toList] at ht
                     obtain ⟨⟨_, a⟩, ha, get⟩ := List.exists_of_findSome?_eq_some ht
                     have hm := atoms a (List.mem_map.mpr ⟨_, ha, rfl⟩)
                     try dsimp only at get
                     split at get
                     · rename_i eqa
                       rw [eqa] at hm
                       cases get
                       exact hm
                     · cases get)
            · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.mp hy
              have hm := atoms a ha
              (cases a <;> (try simp only at hy) <;> first
                | exact movePlaced hm y hy u eq
                | exact otherPlaced R.parts hm y hy u eq)
          · obtain ⟨⟨k, t⟩, hkt, hy⟩ := List.mem_flatMap.mp hy
            have ht := resultIn (R.calls i stmt hi c he) (ofIndexed hkt)
            exact partsPlaced R.parts ht y hy u eq

/-- Every value a TYPE-9 question of the declaration places is in its
domain. -/
private theorem questions (decls : Declarations inv)
    (h : Inputs (domain sc inv) sc inv (typeDecl sc inv).2)
    (fields : ∀ f ∈ sc.d.fields, domain sc inv (elabTy! sc none f.ty))
    (raw : ∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges sc id →
      ∀ u, q.placed = .value u → domain sc inv u) :
    PlacedIn (domain sc inv) (type9Questions sc (typeDecl sc inv).2) := by
  have rules := domainRules sc decls
  have ok : Good (domain sc inv) sc inv (typeDecl sc inv).2 (typeDecl sc inv).2 :=
    (body rules h).run ((headerFaults (TCtx.of sc inv)).run {}).2
  generalize (typeDecl sc inv).2 = cx at ok h ⊢
  obtain ⟨rfl, rfl, _, valid⟩ := ok
  have locals := valid (.refl cx)
  exact questionsIn {
    parts := fun ht mem => part decls ht mem
    header := h.header
    locals := locals
    fields := fields
    raw := raw
    atoms := fun i s hi e he a ha =>
      (atom rules locals ((h.expr i s hi e he ⟨rfl, rfl⟩).atoms a ha)).run {}
    exprs := fun i s hi e he =>
      (expression rules (.refl cx) locals (h.expr i s hi e he ⟨rfl, rfl⟩)).run {}
    calls := fun i s hi c hc =>
      (callExpr rules (.refl cx) locals (h.expr i s hi _ hc ⟨rfl, rfl⟩)).run {}
    destr := fun i s hi q b bs r p k =>
      (atom (a := .move p) rules locals (h.destr i s hi q b bs r p true k)).run {} }

/-! ## TYPE-9 -/

theorem placements (decides : PlacementDecides) (decls : Declarations inv) {sc : NameScope} {cx : TCtx}
    (valid : ∀ q s, (q, s) ∈ type9Questions sc cx → ∀ u, q.placed = .value u → ArgumentType inv ctx nc u)
    (clear : ∀ q s, (q, s) ∈ type9Questions sc cx → (judgeType9 inv [q]).toRejection s = none) :
    ∀ q s, (q, s) ∈ type9Questions sc cx → ∀ u, q.placed = .value u →
      ArgumentType inv ctx nc u ∧ PlacementHolds inv u q.site := by
  intro q s mem u eq
  have ok := clear q s mem
  have v := valid q s mem u eq
  refine ⟨v, ((decides inv decls).2 u q.site v.1).mp ?_⟩
  cases e : (placeSumIn inv (placeSummaries inv) u q.site).refused with
  | none => simp [decidePlacement, placeSumAt, e]
  | some w => simp [judgeType9, judgeType9In, firstReject, eq, misplacedIn, e, Verdict.toRejection] at ok

/-! ## The two parameter numberings -/

open Modules (Generic DeclView LocalName WTok)

/-- The header and local declarations classify each group binder by
spelling. An ordinary position contributes to exactly one numbering. -/
def typeNames (gs : List Generic) : List String :=
  gs.flatMap fun g =>
    if g.kind == "interface" then g.binders.filter Modules.isTypeId
    else if g.kind == "const" then [] else if g.kind == "fn" then [] else [g.name]

private theorem boundsLength (sc : NameScope) :
    (boundsOf sc sc.d).length = (typeNames sc.d.header.generics).length := by
  have h : (header sc).count .ty = (boundsOf sc sc.d).length := PartTypes.header_types sc
  rw [← h]
  unfold header paramHeads typeNames
  apply PartTypes.count_indexed
  intro i g _
  dsimp only
  split
  · cases groupScope sc g with
    | none =>
      refine (PartTypes.binder_count (b := fun s => s) (List.map_id _) ?_).2
      intro b
      split <;> rfl
    | some pair =>
      obtain ⟨r, dst⟩ := pair
      rw [List.map_append, List.count_append]
      refine (congr (congrArg Nat.add ?_) ?_).trans (Nat.add_zero _)
      · refine (PartTypes.binder_count (PartTypes.indexed_snd _) ?_).2
        rintro ⟨j, b⟩
        dsimp only
        repeat' split
        all_goals rfl
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map, ParamHead.kind]
  · repeat' split
    all_goals rfl

/-- A result template uses only actual type binders. No well-formedness
of the unused positions of an external signature is required. -/
theorem typeBinderBound (sc : NameScope) :
    (typeBinders sc.d.header.generics).length ≤ (boundsOf sc sc.d).length := by
  rw [boundsLength]
  generalize sc.d.header.generics = gs
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    simp only [typeBinders, typeNames, List.flatMap_cons, List.length_append] at ih ⊢
    refine Nat.add_le_add ?_ ih
    by_cases empty : g.kind = ""
    · simp [empty]
    · simp only [beq_iff_eq, empty, ↓reduceIte]
      split <;> simp

theorem indexBound {xs : List String} {n : String} (mem : n ∈ xs) :
    xs.findIdx (· == n) < xs.length := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.findIdx_cons, List.length_cons]
    split
    · exact Nat.zero_lt_succ _
    · rename_i ne
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp mem).resolve_left fun e => ne (beq_iff_eq.mpr e.symm)))

theorem typeIndex {n : String} (mem : n ∈ typeNames sc.d.header.generics) :
    typeParamIndex sc.d n < (boundsOf sc sc.d).length := by
  rw [boundsLength, typeParamIndex]
  have sub (gs : List Generic) : (typeBinders gs).Sublist (typeNames gs) := by
    induction gs with
    | nil => exact .slnil
    | cons g gs ih =>
      unfold typeBinders typeNames at *
      rw [List.flatMap_cons, List.flatMap_cons]
      apply List.Sublist.append _ ih
      by_cases group : (g.kind == "interface") = true
      · simp [group]
      by_cases ty : g.kind = ""
      · simp [ty]
      · simp [group, ty]
  have h := sub sc.d.header.generics
  rcases Nat.lt_or_eq_of_le h.length_le with lt | eq
  · exact Nat.lt_of_le_of_lt (List.findIdx_le_length ..) lt
  · rw [h.eq_of_length eq]
    exact indexBound mem

/-- Only the generics contribute type and const declarations to
the local name table. Result names and statement binders are values. -/
def FromHeader (d : DeclView) (l : LocalName) : Prop :=
  match l.sort with
  | .typeParam => l.name ∈ typeNames d.header.generics
  | .constParam => l.name ∈ constBinders d.header.generics
  | _ => True

set_option maxHeartbeats 800000 in
private theorem headerName {d : DeclView} {l : LocalName}
    (mem : l ∈ d.localDecls) : FromHeader d l := by
  unfold Modules.DeclView.localDecls at mem
  simp only [List.mem_append] at mem
  rcases mem with ((((gens | sigs) | params) | results) | defs) | body
  · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp gens
    split at h
    · rename_i group
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      cases ty : Modules.isTypeId b
      · simp only [FromHeader, Modules.groupBinder, ty, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨g, hg, by simp [group, ty, hb]⟩
      · simp only [FromHeader, Modules.groupBinder, ty, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨g, hg, by simp [group, ty, hb]⟩
    · rename_i ordinary
      split at h
      · rename_i c
        obtain rfl := List.mem_singleton.mp h
        exact List.mem_flatMap.mpr ⟨g, hg, by simp only [ordinary, c, ↓reduceIte]; simp⟩
      split at h
      · obtain rfl := List.mem_singleton.mp h
        trivial
      · rename_i c f
        obtain rfl := List.mem_singleton.mp h
        exact List.mem_flatMap.mpr ⟨g, hg, by simp only [ordinary, c, f]; simp⟩
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    split at h
    · rcases List.mem_append.mp h with h | h <;>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> trivial
    · cases h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp params
    trivial
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp results
    trivial
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp defs
    trivial
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    cases k : stmt.kind <;> rw [k] at h
    all_goals repeat' first
      | exact True.intro
      | contradiction
      | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h)
      | (obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h)
      | (rcases List.mem_cons.mp h with rfl | h)
      | split at h

theorem localName {u : NameUse} {l : LocalDecl}
    (unique : LookupUnique) (ls : sc.locals = localsOf sc.d)
    (domain : u.domain ≠ .label) (get : lookup sc u = .ok (.local l)) :
    ∃ n, u.path.single? = some n ∧ l.name = n ∧ l.cls ∈ u.admits ∧
      (l.cls = .genericType → n ∈ typeNames sc.d.header.generics) ∧
      (l.cls = .constGeneric → n ∈ constBinders sc.d.header.generics) ∧
      l.cls ≠ .namedConst ∧ l.cls ≠ .nominalType := by
  cases e : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [e] at get
    split at get <;> cases get
    rename_i eq
    have h : Found.local l ∈ [Found.local l] := List.mem_cons_self
    rw [← eq] at h
    obtain ⟨_, _, m⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, absurd⟩ := List.mem_map.mp m
    cases absurd
  | some n =>
    have one := unique sc u _ domain (by simp [e]) get
    have h : Found.local l ∈ sc.candidates u := by rw [one]; simp
    simp only [NameScope.candidates, e] at h
    obtain ⟨part, cls⟩ := List.mem_filter.mp h
    rcases List.mem_append.mp part with loc | global
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp loc
      cases eq
      obtain ⟨hl, ok⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      have name : l.name = n := ok.1.1
      refine ⟨n, rfl, name, by simpa [Found.cls] using cls, ?_⟩
      rw [← name]
      rw [ls] at hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      have source := headerName hx
      cases p : x.pos <;> cases s : x.sort <;>
        simp [Modules.LocalName.decl, p, s, localClass, FromHeader] at source ⊢ <;> exact source
    · unfold moduleCandidates at global
      have mem := (PartTypes.candidate_mem _ _ [] global).resolve_left (by simp)
      split at mem <;> simp at mem

/-! ## Const arguments, including arguments written by a binding -/

private theorem constTerm {n : Nat} {site : Site} {t : Modules.CTerm}
    (unique : LookupUnique) (checked : CheckedScope sc inv) (bound : ncOf sc ≤ n)
    (resolve : ∀ name, t = .name name → ∃ x, lookup sc (constNameUse name pt site) = .ok x) :
    ∃ a, elabCTerm sc pt site t = .ok a ∧ ConstScoped n a := by
  cases t with
  | num v => exact ⟨.lit v, rfl, True.intro⟩
  | name name =>
    obtain ⟨x, get⟩ := resolve name rfl
    rw [elabCTerm, get]
    cases x with
    | «local» l =>
      obtain ⟨k, hk, _, cls, _, binder, other, _⟩ :=
        localName unique (congrArg NameScope.locals checked.2.2.1) (by intro h; cases h) get
      change some name = some k at hk
      cases hk
      change l.cls ∈ [DeclClass.namedConst, .constGeneric] at cls
      have h := binder (List.mem_singleton.mp ((List.mem_cons.mp cls).resolve_left other))
      exact ⟨_, rfl, Nat.lt_of_lt_of_le (indexBound h) bound⟩
    | target target cls =>
      cases target <;> repeat' first | exact ⟨_, rfl, True.intro⟩ | contradiction | dsimp only | split

private theorem scopedAtToken {n : Nat} {c : Modules.ConstW} {site : Site}
    (lr : LookupByRoleOnly) (unique : LookupUnique) (checked : CheckedScope sc inv)
    (bound : ncOf sc ≤ n) (clean : ConstLookups sc [])
    (written : ∃ w s, (pt, w, s) ∈ sc.d.constRoots ∧ WTok.const c ∈ w) :
    ∃ a, elabConst sc pt site c = .ok a ∧ ConstScoped n a := by
  obtain ⟨w, s, hw, hc⟩ := written
  obtain ⟨root, atRoot⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨tok, atTok⟩ := List.mem_iff_getElem?.mp hc
  let sites := sc.d.sitesAt root tok s
  have nameOk (name : String) (use : Site)
      (here : c.left = .name name ∧ use = sites.left.getD sites.argument ∨
        ∃ op mode, c.op = some (op, mode, .name name) ∧ use = sites.right.getD sites.argument) :
      ∃ x, lookup sc (constNameUse name pt site) = .ok x := by
    rw [lr sc (constNameUse name pt site) (constNameUse name pt use) rfl rfl rfl rfl]
    cases e : lookup sc (constNameUse name pt use) with
    | ok x => exact ⟨x, rfl⟩
    | error miss =>
      obtain ⟨_, _, mem⟩ := clean root tok pt w s c atRoot atTok name use here miss e
      cases mem
  obtain ⟨a, ha, ca⟩ := constTerm (pt := pt) (site := site) (t := c.left) unique checked bound
    (fun name eq => nameOk name _ (.inl ⟨eq, rfl⟩))
  unfold elabConst
  cases hop : c.op with
  | none => exact ⟨a, by rw [ha]; rfl, ca⟩
  | some op =>
    obtain ⟨o, mode, right⟩ := op
    obtain ⟨b, hb, cb⟩ := constTerm (pt := pt) (site := site) (t := right) unique checked bound
      (fun name eq => nameOk name _ (.inr ⟨o, mode, by rw [hop, eq], rfl⟩))
    exact ⟨.op (o ++ mode) a b, by simp only [ha, hb]; rfl, And.intro ca cb⟩

/-- A complete declaration from the same unit and with the same external
interfaces. File membership matters when two records declare the same name. -/
def RecordAt (sc dst : NameScope) : Prop :=
  ∃ m ∈ sc.p.unitModules, ∃ f d, (f, d) ∈ moduleDecls sc.p m ∧
    dst = NameScope.of sc.pr sc.l3 sc.p m f d

theorem RecordAt.selected {dst : NameScope} (src : RecordAt sc dst) :
    ∃ u, Selection.InUnit u dst := by
  obtain ⟨m, hm, f, d, hd, rfl⟩ := src
  cases hu : Modules.boundUnit sc.p with
  | reject | input => simp [Modules.Program.unitModules, hu] at hm
  | ok u =>
    simp only [Modules.Program.unitModules, hu] at hm
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp hd
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hmap
    cases eq
    exact ⟨u, hu, hm, hg, hb⟩

theorem RecordAt.follow {src dst : NameScope} {r d u}
    (origin : RecordAt sc src) (get : scopeOf src r d = some dst)
    (v : Selection.InUnit u dst) : RecordAt sc dst := by
  obtain ⟨⟨n, file⟩, _, rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨m, _, f, b, _, rfl⟩ := origin
  have hu : Modules.boundUnit sc.p = .ok u := v.formed
  refine ⟨n, ?_, file, d, ?_, rfl⟩
  · simp only [Modules.Program.unitModules, hu]
    exact v.home
  · exact List.mem_flatMap.mpr ⟨file, v.file, List.mem_map.mpr ⟨d, v.decl, rfl⟩⟩

def WrittenToken (sc : NameScope) (pt : Point) (tok : WTok) : Prop :=
  ∃ w s, (pt, w, s) ∈ sc.d.constRoots ∧ tok ∈ w

private theorem suppliedToken {a : ConstSlot} {root start j pos : Nat} {ws : List TyW}
    {base : NameScope}
    (supplies : SuppliesConst a sc pt s root start ws j pos)
    (origin : RecordAt base sc) (paths : Selection.Written sc.d ws.flatten)
    (within : ∀ tok ∈ ws.flatten, WrittenToken sc pt tok) :
    WrittenToken a.source a.point (.const a.value) ∧
      RecordAt base a.source ∧
      (a.source = sc ∨ a.source.d.bindsTo.isSome = true) := by
  induction supplies with
  | direct sc pt s root start rest src point _ =>
    rw [src, point]
    exact ⟨within _ List.mem_cons_self, origin, .inl rfl⟩
  | later sc pt s root start it rest xs j useTok exp later ih =>
    exact ih origin (fun tok ht => paths tok (List.mem_append_right _ ht))
      fun tok ht => within tok (List.mem_append_right _ ht)
  | forward sc pt s root start q r iface gi g args j rest target intro get src point _ =>
    rw [src, point]
    refine ⟨within _ ?_, origin, .inl rfl⟩
    have mem : [.const a.value] ∈ args := List.mem_iff_getElem?.mpr ⟨j, get⟩
    exact List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_flatten.mpr ⟨_, mem, List.mem_cons_self⟩))
  | binding sc pt s root start q r b src target args rest j inner group source app child ih =>
    obtain ⟨u, v⟩ := origin.selected
    have hq := paths (.name q 0) (by simp) q
      (by first | exact List.mem_cons_self | simp [Modules.WTok.paths, Modules.WTok.path?])
    have selected := origin.follow source (v.scope (v.binding hq group) source)
    have decl : src.d = b := by
      obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp source
      rfl
    have head : (none, WTok.name target args.length :: args.flatten, b.site) ∈ src.d.constRoots := by
      rw [decl, Modules.DeclView.constRoots]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      rw [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix]
      iterate 4 apply List.mem_append_left
      rw [app]
      exact List.mem_cons_self
    obtain ⟨hw, found, eq | fromBinding⟩ :=
      ih selected (decl.symm ▸ Selection.written_binding app) fun tok ht =>
        ⟨_, _, head, List.mem_cons_of_mem _ ht⟩
    · exact ⟨hw, found, .inr (by rw [eq, decl, app]; rfl)⟩
    · exact ⟨hw, found, .inr fromBinding⟩

/-- The argument's site belongs to the application. Its names belong
to the source of the supplied token, even through a chain of bindings,
and that source is a declaration of the unit. -/
private theorem writtenConstSource (lr : LookupByRoleOnly) (unique : LookupUnique)
    (origin : RecordAt sc sc)
    (sources : ∀ dst, RecordAt sc dst → (dst = sc ∨ dst.d.bindsTo.isSome = true) →
      CheckedScope dst inv ∧ ConstLookups dst [] ∧ ncOf dst ≤ ncOf sc)
    (slot : ConstSlot) (ty : Ty) (written : WrittenConst sc slot ty) :
    (∃ a, elabConst slot.source slot.point slot.sites.argument slot.value = .ok a ∧
      ConstScoped (ncOf sc) a) ∧ RecordAt sc slot.source := by
  obtain ⟨_, pt, s, dom, q, ws, app, supplies, _, _⟩ := written
  obtain ⟨w, pre, rest, tail, root, _, read, how⟩ := app
  have parts := (Selection.partition_items read).symm
  have hw : (pt, w, s) ∈ sc.d.constRoots := List.mem_iff_getElem?.mpr ⟨_, root⟩
  have inside (tok : WTok) (ht : tok ∈ ws.flatten) : WrittenToken sc pt tok := by
    refine ⟨w, s, hw, ?_⟩
    rcases how with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> rw [parts] <;> simp [ht]
  have paths : Selection.Written sc.d w.tail := Selection.written_root_tail hw
  have args : Selection.Written sc.d ws.flatten := by
    intro tok ht
    apply paths tok
    have hr : tok ∈ rest := by rw [parts]; exact List.mem_append_left _ ht
    rcases how with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> cases pre <;> simp [hr]
  obtain ⟨hwritten, selected, src⟩ := suppliedToken supplies origin args inside
  obtain ⟨checked, clean, bound⟩ := sources slot.source selected src
  exact ⟨scopedAtToken lr unique checked bound clean hwritten, selected⟩

private theorem writtenConst (lr : LookupByRoleOnly) (unique : LookupUnique)
    (origin : RecordAt sc sc)
    (sources : ∀ dst, RecordAt sc dst → (dst = sc ∨ dst.d.bindsTo.isSome = true) →
      CheckedScope dst inv ∧ ConstLookups dst [] ∧ ncOf dst ≤ ncOf sc)
    (slot : ConstSlot) (ty : Ty) (written : WrittenConst sc slot ty) :
    ∃ a, elabConst slot.source slot.point slot.sites.argument slot.value = .ok a ∧
      ConstScoped (ncOf sc) a :=
  (writtenConstSource (inv := inv) lr unique origin sources slot ty written).1

/-! ## The two spellings of a run referent -/

theorem ExpandedItem.one {w : TyW} (item : ExpandedItem sc P pt s w)
    (e : expandItemAt (FullArguments.bound sc.p + 1) sc pt s w = pure (.ok [.ty t])) : P t := by
  obtain ⟨xs, m, h, valid⟩ := item
  rw [e] at h
  cases h
  exact valid _ List.mem_cons_self

/-- At a type position the head does not expand a group. In the case
of a local type parameter, read its index directly from the header. -/
private theorem ordinary {w : TyW} (unique : LookupUnique) (checked : CheckedScope sc inv)
    (param : ∀ k, domain sc inv (.param k) → P (.param k))
    (item : ExpandedItem sc P pt s w) (read : elabTy sc pt s w = .ok t) :
    P t := by
  cases w with
  | nil =>
    obtain ⟨_, shape, _⟩ := elab_shape read
    cases oneType shape
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨found, as, get, head⟩ := elabTy_name read
      cases found with
      | «local» l =>
        have eq := Except.ok.inj (head.symm.trans (elab_strip read))
        have eq : strip t = .param (typeParamIndex sc.d l.name) := eq.symm
        obtain rfl := strip_param eq
        obtain ⟨n, _, name, cls, binder, _, _, other⟩ :=
          localName unique (congrArg NameScope.locals checked.2.2.1) (by intro h; cases h) get
        change l.cls ∈ [DeclClass.genericType, .nominalType] at cls
        have h := binder ((List.mem_cons.mp cls).resolve_right fun e => other (List.mem_singleton.mp e))
        apply param
        apply ArgumentType.param
        exact typeIndex (sc := sc) (name.symm ▸ h)
      | target dst cls =>
        apply item.one
        simp [expandItemAt, PartTypes.ordinary_target get, read]
        all_goals rfl
    | const c =>
      obtain ⟨_, head, _⟩ := elab_shape read
      have h := oneType head
      simp only [shapeArgs, List.length_cons, shapeItems] at h
      split at h <;> cases h
    | fnArg q k =>
      obtain ⟨_, head, _⟩ := elab_shape read
      have h := oneType head
      simp only [shapeArgs, List.length_cons, shapeItems] at h
      split at h <;> cases h
    | prim | run =>
      apply item.one
      simp [expandItemAt, read]
      all_goals rfl

theorem binderType {g : Generic} {n : String}
    (mem : g ∈ sc.d.header.generics) (group : g.kind = "interface")
    (binder : n ∈ g.binders) (ty : Modules.isTypeId n = true) :
    domain sc inv (.param (typeParamIndex sc.d n)) := by
  apply ArgumentType.param
  apply typeIndex
  exact List.mem_flatMap.mpr ⟨g, mem, by simp [group, binder, ty]⟩

theorem fromIntro {r i g} (h : (i, g) ∈ introductions sc r) :
    g ∈ sc.d.header.generics ∧ g.kind = "interface" := by
  obtain ⟨mem, ok⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨(List.of_mem_zip mem).2, ok.1⟩

/-- The same element is selected by the complete child list and by
the type projection, even if several written items supply it. -/
private theorem paged {w : TyW} {u : Ty} (items : Items sc inv)
    (written : WrittenItem sc pt s w)
    (project : ∀ a, ItemAt sc pt s w a → ∀ u, typePart a = some u → P u)
    (read : elabTy sc pt s w = .ok (.run true u)) : P u := by
  obtain ⟨xs, exp, element, _⟩ := items.expand pt s w written
  obtain ⟨a, rfl, part⟩ := element u read
  exact project a ⟨[a], exp, List.mem_cons_self⟩ u part

/-- The value part of a written type comes from a projected item, a
type binder, or the unit fallback. Preserve the distinction between
this part and a reference-only outer run. -/
def Referent (P : Ty → Prop) (t : Ty) : Prop :=
  P t ∨ ∃ b u, t = .run b u ∧ P u

theorem readReferent {w : TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : WrittenItem sc pt s w) (read : elabTy sc pt s w = .ok t)
    (param : ∀ k, domain sc inv (.param k) → P (.param k))
    (project : ∀ a, ItemAt sc pt s w a → ∀ u, typePart a = some u → P u) :
    Referent P t := by
  have h := items.body encoding written project
  unfold referentItems at h
  split at h
  · obtain ⟨u, rfl, ok⟩ := elab_contiguous_inv read
    exact .inr ⟨false, u, rfl, ordinary unique checked param (h _ rfl) ok⟩
  · split at h
    · rename_i found
      obtain ⟨u, rfl⟩ := elab_paged_run found read
      exact .inr ⟨true, _, rfl, paged items written project read⟩
    · exact .inl (ordinary unique checked param (h _ rfl) read)
  · exact .inl (ordinary unique checked param (h _ rfl) read)

theorem readOrdinary {w : TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : WrittenItem sc pt s w) (read : elabTy sc pt s w = .ok t)
    (same : referentItems sc pt s w = [w])
    (param : ∀ k, domain sc inv (.param k) → P (.param k))
    (project : ∀ a, ItemAt sc pt s w a → ∀ u, typePart a = some u → P u) : P t :=
  ordinary unique checked param (items.body encoding written project w same) read

theorem writtenReferent {w : TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (_lr : LookupByRoleOnly) (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : WrittenItem sc pt s w)
    (unit : P .unit) (param : ∀ k, domain sc inv (.param k) → P (.param k))
    (project : ∀ a, ItemAt sc pt s w a → ∀ u, typePart a = some u → P u) :
    Referent P (elabTy! sc pt w) := by
  unfold elabTy!
  cases e : elabTy sc pt default w with
  | error => exact .inl unit
  | ok u =>
    refine readReferent encoding unique checked items written ?_ param project
    have same := PartTypes.type_site sc pt default s w
    rw [e] at same
    cases h : elabTy sc pt s w <;> rw [h] at same <;> cases same
    rfl

private theorem domainOfReferent (h : Referent (domain sc inv) t) : domain sc inv t := by
  rcases h with h | ⟨_, _, rfl, elem⟩
  · exact h
  · exact ArgumentType.run.mpr elem

private theorem readType {w : TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : WrittenItem sc pt s w) (read : elabTy sc pt s w = .ok t) :
    domain sc inv t :=
  domainOfReferent (readReferent encoding unique checked items written read (fun _ h => h)
    fun a item => items.valid s a (.inr (.inl ⟨pt, w, written, item⟩)))

private theorem writtenType {w : TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (lr : LookupByRoleOnly) (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : WrittenItem sc pt s w) : domain sc inv (elabTy! sc pt w) :=
  domainOfReferent (writtenReferent encoding unique lr checked items written ArgumentType.unit
    (fun _ h => h) fun a item => items.valid s a (.inr (.inl ⟨pt, w, written, item⟩)))

/-- Stripping a referent changes a successful reading only at the
outer run, in either of its two spellings. -/
theorem referent_eq {w : TyW} {u : Ty} (read : elabTy sc pt s w = .ok u)
    (ordinary : ∀ b v, u ≠ .run b v) : referentItems sc pt s w = [w] := by
  unfold referentItems
  split
  · obtain ⟨v, eq, _⟩ := elab_contiguous_inv read
    exact (ordinary false v eq).elim
  · split
    · rename_i get
      obtain ⟨v, eq⟩ := elab_paged_run get read
      exact (ordinary true v eq).elim
    · rfl
  · rfl

/-- A name written with no items keeps its own item: as a paged run it
would read an element that its empty item list cannot supply. -/
theorem bare_referent {q : Modules.Path} (items : Items sc inv)
    (written : WrittenItem sc pt s [.name q 0]) (read : elabTy sc pt s [.name q 0] = .ok t) :
    referentItems sc pt s [.name q 0] = [[.name q 0]] := by
  obtain ⟨xs, exp, element, _⟩ := items.expand pt s _ written
  revert exp
  simp only [referentItems, takeItems]
  split
  · rename_i found
    intro exp
    obtain ⟨u, rfl⟩ := elab_paged_run found read
    obtain ⟨a, rfl, _⟩ := element _ read
    cases exp
  · intro _
    rfl

/-- The application statement expands a run's element, while a call
reads the whole run. Reading a run as one type leaves the binding memo
alone. Keep the remaining items together, so every repeated binding
sees exactly the entries supplied by its earlier siblings. -/
private theorem argumentStream {ws : List TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : ∀ w ∈ ws, WrittenItem sc pt s w) :
    ∃ vs as, Expands sc pt s vs as ∧ (∀ a ∈ as, ArgumentUse sc s a) ∧
      ∀ m xs, fromMemo sc pt s m ws = some xs →
        ∃ ys, fromMemo sc pt s m vs = some ys ∧
          (∀ x ∈ xs, x ∈ ys ∨ Fits sc inv x) ∧
          ((∀ w ∈ ws, ∀ b u, elabTy sc pt s w ≠ .ok (.run b u)) → vs = ws) := by
  induction ws with
  | nil => exact ⟨[], [], .nil .., by simp, fun _ xs h => ⟨xs, h, (fun _ hx => .inl hx), fun _ => rfl⟩⟩
  | cons w ws ih =>
    obtain ⟨vs, as, exp, uses, keep⟩ := ih (fun v hv => written v (List.mem_cons_of_mem _ hv))
    have source := written w List.mem_cons_self
    by_cases same : referentItems sc pt s w = [w]
    · obtain ⟨bs, head, _⟩ := items.expand pt s w source
      have use (a : Argument) (ha : a ∈ bs) : ArgumentUse sc s a :=
        .inr (.inl ⟨pt, w, source, bs, head, ha⟩)
      rw [same] at head
      refine ⟨w :: vs, bs ++ as, .append _ _ _ _ _ _ _ head exp,
        fun a ha => (List.mem_append.mp ha).elim (use a) (uses a), ?_⟩
      intro m xs h
      obtain ⟨front, next, tail, step, rest, rfl⟩ := splitExpansion h
      obtain ⟨ys, found, valid, whole⟩ := keep next tail rest
      refine ⟨front ++ ys, ?_, ?_, fun ok => congrArg (List.cons w)
        (whole (fun v hv => ok v (List.mem_cons_of_mem _ hv)))⟩
      · rw [fromCons step, found]
        rfl
      intro x hx
      rcases List.mem_append.mp hx with first | later
      · exact .inl (List.mem_append_left _ first)
      exact (valid x later).imp_left (List.mem_append_right _)
    · have run : expandItemAt (FullArguments.bound sc.p + 1) sc pt s w =
          pure ((elabTy sc pt s w).map fun t => [XArg.ty t]) := by
        unfold referentItems at same
        split at same
        · simp only [expandItemAt]
        · split at same <;> try contradiction
          rename_i lookupOk
          simp only [expandItemAt, PartTypes.ordinary_target lookupOk]
        · contradiction
      refine ⟨vs, as, exp, uses, ?_⟩
      intro m xs h
      obtain ⟨front, next, tail, step, rest, rfl⟩ := splitExpansion h
      rw [run] at step
      cases ty : elabTy sc pt s w <;> rw [ty] at step <;> cases step
      obtain ⟨ys, found, valid, _⟩ := keep _ _ rest
      refine ⟨ys, found, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with first | later
        · obtain rfl := List.mem_singleton.mp first
          exact .inr (readType encoding unique checked items source ty)
        exact valid x later
      · intro ok
        exact (same (referent_eq ty (fun b u eq =>
          ok w List.mem_cons_self b u (eq ▸ ty)))).elim

private theorem splitItem {w : TyW} {ws : List TyW} {xs : List Argument}
    (ex : Expands sc pt s (w :: ws) xs) :
    ∃ ys zs, Expands sc pt s [w] ys ∧ Expands sc pt s ws zs ∧ xs = ys ++ zs := by
  cases ws with
  | nil => exact ⟨xs, [], ex, .nil _ _ _, (List.append_nil _).symm⟩
  | cons x rest =>
    cases ex with
    | append =>
      rename_i first more
      exact ⟨_, _, first, more, rfl⟩

private theorem noRunItem {rest : TyW} {xs : List Argument}
    (ex : Expands sc pt s [.run :: rest] xs) : False := by
  generalize eq : [WTok.run :: rest] = ws at ex
  induction ex with
  | append _ _ _ _ _ _ _ _ _ first _ =>
    cases eq
    exact first rfl
  | atom _ _ _ _ t a _ read _ part =>
    cases eq
    obtain ⟨u, rfl, _⟩ := contiguous read
    cases a <;> cases part
  | _ => simp at eq

/-- An item a list gives arguments for is not a run, so its own expansion is
the one its written item has. -/
private theorem expandedReferent {w : TyW} {xs : List Argument} (ex : Expands sc pt s [w] xs) :
    referentItems sc pt s w = [w] := by
  unfold referentItems
  split
  · exact (noRunItem ex).elim
  · split
    · rename_i get
      obtain ⟨t, shape, value⟩ := ex.name_type (PartTypes.ordinary_target get)
      obtain ⟨found, args, hit, eq⟩ := shapeTy_name shape
      rw [get] at hit
      cases hit
      exact (value true _ eq).elim
    · rfl
  · rfl

private theorem expandedUses {ws : List TyW} {xs : List Argument} (ex : Expands sc pt s ws xs)
    (written : ∀ w ∈ ws, WrittenItem sc pt s w) : ∀ a ∈ xs, ArgumentUse sc s a := by
  induction ws generalizing xs with
  | nil =>
    cases ex
    exact fun _ h => nomatch h
  | cons w ws ih =>
    obtain ⟨ys, zs, first, rest, rfl⟩ := splitItem ex
    intro a ha
    rcases List.mem_append.mp ha with head | tail
    · exact .inr (.inl ⟨pt, w, written w List.mem_cons_self, ys,
        (expandedReferent first).symm ▸ first, head⟩)
    · exact ih rest (fun v hv => written v (List.mem_cons_of_mem _ hv)) a tail

private theorem writtenArguments {ws : List TyW} (encoding : ArgumentEncoding) (unique : LookupUnique)
    (checked : CheckedScope sc inv) (items : Items sc inv)
    (written : ∀ w ∈ ws, WrittenItem sc pt s w) : arguments sc inv pt s ws := by
  obtain ⟨vs, as, exp, uses, keep⟩ := argumentStream encoding unique checked items written
  obtain ⟨ys, ok, valid⟩ := items.list encoding exp uses
  change WhenSome _ (fromMemo sc pt s [] ws)
  cases h : fromMemo sc pt s [] ws with
  | none => trivial
  | some xs =>
    obtain ⟨zs, found, retained, _⟩ := keep [] xs h
    rw [ok] at found
    cases found
    refine ⟨fun x hx => (retained x hx).elim (valid x) id, fun φ fns => ?_⟩
    unfold writtenFns at fns
    obtain ⟨zs, got, rfl⟩ := Option.map_eq_some_iff.mp fns
    have ex := FullArguments.reads.1 _ _ _ _ _ got
    obtain ⟨_, faithful⟩ := encoding
    obtain ⟨args, eq, kinds⟩ := faithful.expandedKinds ex
    have same : args = xs := Option.some.inj
      ((show fromMemo sc pt s [] ws = some args from congrArg Prod.fst eq).symm.trans h)
    subst same
    refine ⟨fun g hg => ?_, by rw [kinds]; exact function_count zs⟩
    obtain ⟨a, ha, part⟩ := PartTypes.mem_fnParts hg
    exact items.fns s a (expandedUses ex written a ha) g part

/-! ## Reading a declaration in its own scope -/

theorem argumentChecks {typed} (ok : argumentReports sc inv typed = []) :
    groupFaults sc sc.d = [] ∧ writtenType8Faults sc inv = [] := by
  obtain ⟨coarse, precise⟩ := List.append_eq_nil_iff.mp ok
  rw [precise] at coarse
  simp only [List.any_nil, Bool.and_false, Bool.not_false] at coarse
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at coarse
  simp only [List.append_eq_nil_iff] at coarse
  exact ⟨coarse.1.1.1.1.1.1.1.2, coarse.2⟩

structure Readings (sc : NameScope) (inv : Inventory) : Prop where
  type : ∀ {pt s w}, WrittenItem sc pt s w → domain sc inv (elabTy! sc pt w)
  success : ∀ {pt s w t}, WrittenItem sc pt s w → elabTy sc pt s w = .ok t → domain sc inv t
  args : ∀ {pt s ws}, (∀ w ∈ ws, WrittenItem sc pt s w) → arguments sc inv pt s ws
  groups : groupFaults sc sc.d = []
  arity : HeaderArity sc inv

private theorem readings (encoding : ArgumentEncoding) (application : ApplicationChecks sc)
    (unique : LookupUnique) (lr : LookupByRoleOnly) (checked : CheckedScope sc inv)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (source : SourceFormat sc.p) (decls : Declarations inv) : Readings sc inv := by
  have arity : HeaderArity sc inv := by
    obtain ⟨_, _, _, _, _, eq⟩ := checked
    subst eq
    intro _ _ _ found known
    exact PartTypes.construction_arity decls rfl rfl rfl found known
  have uses := itemsOf application pass source checked
  refine ⟨fun h => writtenType encoding unique lr checked uses h,
    fun h => readType encoding unique checked uses h,
    fun h => writtenArguments encoding unique checked uses h, ?_, arity⟩
  have clean := ((pass sc.m checked.1).2.2 sc.f sc.d checked.2.1).2.2
  rw [← checked.2.2.1] at clean
  exact (argumentChecks clean).1

private theorem raw {w : TyW} (h : (pt, w, s) ∈ sc.d.writtenTypes) : WrittenItem sc pt s w := by
  left
  unfold expansionItems nonInitializerItems
  iterate 5 apply List.mem_append_left
  exact h

theorem headerItem
    (x : Param) (hx : x ∈ sc.d.header.params ++ sc.d.header.results) :
    WrittenItem sc none sc.d.site x.ty := by
  apply raw
  unfold Modules.DeclView.writtenTypes
  iterate 5 apply List.mem_append_left
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem Readings.header (reads : Readings sc inv)
    (x : Param) (hx : x ∈ sc.d.header.params ++ sc.d.header.results) :
    modes sc inv (paramMT sc x) := by
  apply paramMode
  exact reads.type (headerItem x hx)

theorem constFormalItem {g : Generic}
    (mem : g ∈ sc.d.header.generics) (kind : (g.kind == "const") = true) :
    WrittenItem sc none sc.d.site g.ty := by
  apply raw
  unfold Modules.DeclView.writtenTypes
  iterate 4 apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨mem, kind⟩, rfl⟩)

theorem Readings.constFormal (reads : Readings sc inv) {g : Generic}
    (mem : g ∈ sc.d.header.generics) (kind : (g.kind == "const") = true) :
    domain sc inv (elabTy! sc none g.ty) := by
  exact reads.type (constFormalItem mem kind)

theorem Readings.field (reads : Readings sc inv) (f : Modules.FieldView)
    (hf : f ∈ sc.d.fields) : domain sc inv (elabTy! sc none f.ty) := by
  apply reads.type (s := f.site)
  apply raw
  unfold Modules.DeclView.writtenTypes
  iterate 3 apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)

theorem constantItem (nonempty : sc.d.constTy ≠ []) :
    WrittenItem sc none sc.d.site sc.d.constTy := by
  apply raw
  unfold Modules.DeclView.writtenTypes
  iterate 2 apply List.mem_append_left
  apply List.mem_append_right
  cases ty : sc.d.constTy with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem Readings.constant (reads : Readings sc inv) :
    domain sc inv (elabTy! sc none sc.d.constTy) := by
  by_cases empty : sc.d.constTy = []
  · rw [empty]
    exact ArgumentType.unit
  exact reads.type (constantItem empty)

/-- A constant's declared type is read before its initializer is evaluated. -/
theorem constantApplied (ea : ExpandedArguments) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (checked : CheckedScope sc inv) (formed : Formed sc.pr sc.l3 sc.p) :
    Applied inv (elabTy! sc none sc.d.constTy) := by
  have decls : Declarations inv := checked.2.2.2.2.2.symm ▸ formed.declarations
  exact (readings ea.2.2.2.2.2 (applicationOf ea checked) unique lr checked formed.arguments formed.source decls).constant.1

theorem formalItem {g : Generic}
    (mem : g ∈ sc.d.header.generics) {sig : Modules.FnSigW} (get : g.fnSig = some sig)
    (x : Param) (hx : x ∈ sig.results) :
    WrittenItem sc none sc.d.site x.ty := by
  left
  unfold expansionItems nonInitializerItems
  iterate 4 apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨x.ty, ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨sig, List.mem_filterMap.mpr ⟨g, mem, get⟩,
    List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩⟩

theorem Readings.formal (reads : Readings sc inv) {g : Generic}
    (mem : g ∈ sc.d.header.generics) {sig : Modules.FnSigW} (get : g.fnSig = some sig)
    (x : Param) (hx : x ∈ sig.results) : modes sc inv (paramMT sc x) := by
  apply paramMode
  exact reads.type (formalItem mem get x hx)

theorem memberItem {m : Modules.MemberView}
    (mem : m ∈ sc.d.members) (x : Param) (hx : x ∈ m.sig.results) :
    WrittenItem sc none m.site x.ty := by
  left
  unfold expansionItems nonInitializerItems
  iterate 3 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨m, mem, List.mem_map.mpr ⟨x.ty,
    List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩, rfl⟩⟩

theorem Readings.member (reads : Readings sc inv) {m : Modules.MemberView}
    (mem : m ∈ sc.d.members) (x : Param) (hx : x ∈ m.sig.results) :
    modes sc inv (paramMT sc x) := by
  apply paramMode
  exact reads.type (memberItem mem x hx)

theorem suffixItem {i stmt e text w}
    (whereAt : (i, stmt) ∈ indexed sc.d.stmts) (he : e ∈ stmt.exprs)
    (lit : AtomW.lit text w s ∈ e.atoms) (read : elabTy sc (some i) s w = .ok t) :
    WrittenItem sc (some i) s w := by
  cases w with
  | nil =>
    obtain ⟨_, shape, _⟩ := elab_shape read
    cases oneType shape
  | cons tok rest =>
    apply raw
    unfold Modules.DeclView.writtenTypes
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(i, stmt), whereAt, List.mem_append_left _ ?_⟩
    exact List.mem_filterMap.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, lit⟩), rfl⟩

theorem Readings.suffix (reads : Readings sc inv) {i stmt e text w}
    (whereAt : (i, stmt) ∈ indexed sc.d.stmts) (he : e ∈ stmt.exprs)
    (lit : AtomW.lit text w s ∈ e.atoms) : AtomSource (domain sc inv) sc (some i) (.lit text w s) := by
  intro u read
  exact reads.success (suffixItem whereAt he lit read) read

theorem writtenCallItem {i c} (hc : (i, c) ∈ sc.d.writtenCalls)
    (w : TyW) (hw : w ∈ c.bare ++ c.targs) : WrittenItem sc (some i) c.site w := by
  apply raw
  unfold Modules.DeclView.writtenTypes
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, c), hc, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)

/-- TYPE-8 checks the whole explicit item, including a run at the
outermost position. Thus a successful call reads exactly the expanded
arguments that give rise to its requests. -/
theorem callExpansion {i c} (hc : (i, c) ∈ sc.d.writtenCalls)
    (encoding : ArgumentEncoding) (unique : LookupUnique) (checked : CheckedScope sc inv)
    (items : Items sc inv) (clean : writtenType8Faults sc inv = [])
    {ws xs} (mem : ∀ w ∈ ws, w ∈ c.bare ++ c.targs)
    (ok : (expandArgs sc (some i) c.site ws).1 = some xs) :
    ∃ as, Expands sc (some i) c.site ws as ∧ ∀ a ∈ as, ArgumentUse sc c.site a := by
  obtain ⟨vs, as, exp, uses, keep⟩ := argumentStream encoding unique checked items
    (fun w hw => writtenCallItem hc w (mem w hw))
  obtain ⟨_, _, _, same⟩ := keep [] xs ok
  refine ⟨as, ?_, uses⟩
  suffices vs = ws by rwa [← this]
  apply same
  intro w hw b u h
  unfold writtenType8Faults at clean
  simp only [List.append_eq_nil_iff] at clean
  have test := List.flatMap_eq_nil_iff.mp clean.1.1.1.1.1.1 (some i, w, c.site)
    (by
      iterate 4 apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨(i, c), hc, List.mem_map.mpr ⟨w, mem w hw, rfl⟩⟩)
  cases b <;> simp [form_of_elab h, type8Faults, type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at test

theorem Readings.call (reads : Readings sc inv) {i c}
    (hc : (i, c) ∈ sc.d.writtenCalls) (sig : signatures sc inv c (resolved sc inv (some i) c)) :
    CallSource sc inv (some i) c := by
  exact ⟨reads.args (fun w hw => writtenCallItem hc w (List.mem_append_right _ hw)),
    reads.args (fun w hw => writtenCallItem hc w (List.mem_append_left _ hw)), sig, reads.arity⟩

/-! ## Binder counts at an interface introduction -/

private theorem weakenConst {n m : Nat} (le : n ≤ m) {a : CArg} (h : ConstScoped n a) :
    ConstScoped m a := by
  induction a with
  | param => exact Nat.lt_of_lt_of_le h le
  | op _ _ _ left right =>
    rw [ConstScoped] at h
    exact And.intro (left h.1) (right h.2)
  | _ => trivial

private theorem weakenFn {nt mt n m : Nat} (types : nt ≤ mt) (consts : n ≤ m) :
    (∀ t : Ty, Scoped nt n t → Scoped mt m t) ∧ ∀ g : FnTy, ScopedFn nt n g → ScopedFn mt m g := by
  apply tyFnInduction
  case named =>
    intro d ts cs fs tys fns h
    obtain ⟨a, b, c⟩ := scoped_named.mp h
    exact scoped_named.mpr ⟨fun t ht => tys t ht (a t ht), fun k hk => weakenConst consts (b k hk),
      fun g hg => fns g hg (c g hg)⟩
  case run => exact fun _ _ ih h => scoped_run.mpr (ih (scoped_run.mp h))
  case param =>
    intro j h
    have lt := Nat.lt_of_lt_of_le (h.1 j (by simp [Ty.paramsIn])) types
    simp [Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs, lt]
  case fn =>
    intro r ts cs fs tys fns h
    obtain ⟨a, b, c⟩ := scoped_fn.mp h
    exact scoped_fn.mpr ⟨fun t ht => tys t ht (a t ht), fun k hk => weakenConst consts (b k hk),
      fun g hg => fns g hg (c g hg)⟩
  case fnParam => exact fun _ _ => trivial
  all_goals
    intros
    simp [Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]

private theorem weaken {dst : NameScope}
    (types : (boundsOf dst dst.d).length ≤ (boundsOf sc sc.d).length)
    (consts : ncOf dst ≤ ncOf sc) (h : domain dst inv t) : domain sc inv t :=
  ⟨h.1, (weakenFn types consts).1 t h.2⟩

theorem emptyScope (none : sc.d.header.generics = []) (h : domain sc inv t) : Scoped 0 0 t := by
  have s := h.2
  unfold ncOf at s
  rw [boundsLength, none] at s
  exact s

theorem closed {dst : NameScope} (none : dst.d.header.generics = [])
    (h : domain dst inv t) : domain sc inv (t.subst [] [] []) := by
  have scope := emptyScope none h
  exact ⟨h.1.subst (σ := []) (φ := []) (by simp) [] (by simp),
    Scoped.subst (σ := []) (ρ := []) (φ := []) scope (by simp) (by simp) (by simp)⟩

theorem groupDecl {g : Generic} {r dst}
    (scope : groupScope sc g = some (r, dst)) :
    ∃ q, g.group = some q ∧ groupInterface sc.pr sc.p sc.m sc.f g = some dst.d ∧
      (dst.d.kind == .interface) = true := by
  unfold groupScope at scope
  unfold groupInterface
  split at scope <;> try contradiction
  rename_i q eq
  rw [eq]
  split at scope <;> try contradiction
  rename_i ref d target
  simp only [target]
  split at scope <;> try contradiction
  rename_i kind
  obtain ⟨src, source, e⟩ := Option.map_eq_some_iff.mp scope
  cases e
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp source
  exact ⟨q, rfl, by simp [kind]; rfl, kind⟩

private theorem groupChecks {g : Generic} {r dst} (clean : groupFaults sc sc.d = [])
    (mem : g ∈ sc.d.header.generics) (scope : groupScope sc g = some (r, dst)) :
    g.binders.length = (dst.d.header.generics.filter (·.kind != "interface")).length ∧
    ((dst.d.header.generics.zip g.binders).any fun (h, b) =>
      (h.kind == "") != Modules.isTypeId b) = false := by
  obtain ⟨q, path, found, _⟩ := groupDecl scope
  unfold groupFaults at clean
  have gs := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1).1
  have ok := (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp gs g mem)).2
  simp only [path, found] at ok
  split at ok
  · rename_i ne
    simp [ok] at ne
  · split at ok
    · contradiction
    · rename_i h
      simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Bool.not_eq_true] at h
      exact ⟨Classical.byContradiction h.1.1.2, h.2⟩

theorem binderLengths {gs : List Generic} {bs : List String}
    (legal : ∀ g ∈ gs, g.kind = "" ∨ g.kind = "const")
    (len : bs.length = gs.length)
    (kinds : ((gs.zip bs).any fun (h, b) => (h.kind == "") != Modules.isTypeId b) = false) :
    (typeNames gs).length = (bs.filter Modules.isTypeId).length ∧
    (constBinders gs).length = (bs.filter (!Modules.isTypeId ·)).length := by
  induction gs generalizing bs with
  | nil =>
    cases bs <;> first | exact ⟨rfl, rfl⟩ | contradiction
  | cons g gs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff] at kinds
      obtain ⟨ty, cn⟩ := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx)) len kinds.2
      unfold typeNames at ty ⊢
      unfold constBinders at cn ⊢
      simp only [List.flatMap_cons, List.length_append, ty, cn]
      rcases legal g List.mem_cons_self with name | name <;>
        cases id : Modules.isTypeId b <;>
        simp [name, id, Nat.add_comm] at kinds ⊢

/-- The interface contributes only type and const binders, aligned
position by position with their names in this introduction. -/
theorem groupInputs {g : Generic} {r dst} (clean : groupFaults sc sc.d = [])
    (mem : g ∈ sc.d.header.generics) (scope : groupScope sc g = some (r, dst))
    (legal : ∀ h ∈ dst.d.header.generics,
      h.kind = "" ∨ h.kind = "const" ∨ h.kind = "fn" ∨ h.kind = "interface")
    (ok : groupFaults dst dst.d = []) :
    (∀ h ∈ dst.d.header.generics, h.kind = "" ∨ h.kind = "const") ∧
    g.binders.length = dst.d.header.generics.length ∧
    ((dst.d.header.generics.zip g.binders).any fun (h, b) =>
      (h.kind == "") != Modules.isTypeId b) = false := by
  obtain ⟨len, kinds⟩ := groupChecks clean mem scope
  obtain ⟨_, _, _, iface⟩ := groupDecl scope
  unfold groupFaults at ok
  have hdr := (List.append_eq_nil_iff.mp ok).2
  rw [ite_eq_left iface] at hdr
  have params (h : Generic) (hh : h ∈ dst.d.header.generics) : h.kind = "" ∨ h.kind = "const" := by
    have allow := List.filterMap_eq_nil_iff.mp hdr h hh
    rcases legal h hh with k | k | k | k
    · exact .inl k
    · exact .inr k
    · simp [k] at allow
    · simp [k] at allow
  have all : dst.d.header.generics.filter (·.kind != "interface") = dst.d.header.generics := by
    apply List.filter_eq_self.mpr
    intro h hh
    rcases params h hh with k | k <;> simp [k]
  rw [all] at len
  exact ⟨params, len, kinds⟩

structure Introduction (sc : NameScope) (inv : Inventory) (g : Generic) (dst : NameScope) : Prop where
  mem : g ∈ sc.d.header.generics
  kind : g.kind = "interface"
  reads : Readings dst inv
  types : (boundsOf dst dst.d).length = (g.binders.filter Modules.isTypeId).length
  consts : ncOf dst = (g.binders.filter (!Modules.isTypeId ·)).length

theorem Introduction.weaken {g dst} (group : Introduction sc inv g dst)
    (h : domain dst inv t) : domain sc inv t := by
  obtain ⟨before, after, eq⟩ := List.append_of_mem group.mem
  apply Scope.weaken _ _ h
  · rw [group.types, boundsLength, eq]
    unfold typeNames
    rw [List.flatMap_append, List.flatMap_cons]
    simp only [group.kind, beq_self_eq_true, ↓reduceIte, List.length_append]
    omega
  · rw [group.consts]
    unfold ncOf constBinders
    rw [eq, List.flatMap_append, List.flatMap_cons]
    simp only [group.kind, beq_self_eq_true, ↓reduceIte, List.length_append]
    omega

theorem Introduction.member {g dst} (group : Introduction sc inv g dst)
    {m : Modules.MemberView} (hm : m ∈ dst.d.members) (x : Param) (hx : x ∈ m.sig.results) :
    modes sc inv ((paramMT dst x).subst
      ((g.binders.filter Modules.isTypeId).map fun b => Ty.param (typeParamIndex sc.d b))
      ((g.binders.filter (!Modules.isTypeId ·)).map fun b => CArg.param (constParamIndex sc.d b)) []) := by
  apply modeSubst (group.reads.member hm x hx)
  · rw [List.length_map]; exact group.types
  · rw [List.length_map]; exact group.consts
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
    obtain ⟨binder, ty⟩ := List.mem_filter.mp hn
    exact binderType group.mem group.kind binder ty
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    apply indexBound
    exact List.mem_flatMap.mpr ⟨g, group.mem, by simpa only [group.kind, beq_self_eq_true, ↓reduceIte] using hn⟩
  · simp

def Introductions (sc : NameScope) (inv : Inventory) :=
  ∀ g ∈ sc.d.header.generics, g.kind = "interface" →
    ∀ r dst, groupScope sc g = some (r, dst) → Introduction sc inv g dst

/-- A const binder gets its declaration's type or one header position
of the introduced interface. A member contributes a function only. -/
private theorem constBinder {name : String} (reads : Readings sc inv)
    (groups : Introductions sc inv) (mem : XParam.c name t ∈ expandParams sc sc.d.header.generics) :
    domain sc inv t := by
  obtain ⟨hd, mem, e⟩ := List.mem_map.mp mem
  unfold paramHeads at mem
  obtain ⟨⟨i, g⟩, hg, h⟩ := List.mem_flatMap.mp mem
  have written := (List.of_mem_zip hg).2
  dsimp only at h
  split at h
  · rename_i kind
    cases src : groupScope sc g with
    | none =>
      rw [src] at h
      obtain ⟨b, _, eq⟩ := List.mem_map.mp h
      split at eq <;> subst eq <;> cases e
      exact ArgumentType.u64
    | some pair =>
      obtain ⟨r, dst⟩ := pair
      have intro := groups g written (beq_iff_eq.mp kind) r dst src
      rw [src] at h
      rcases List.mem_append.mp h with binder | member
      · obtain ⟨⟨j, b⟩, _, eq⟩ := List.mem_map.mp binder
        dsimp only at eq
        cases atIndex : dst.d.header.generics[j]? with
        | none =>
          simp only [atIndex] at eq
          split at eq <;> subst eq <;> cases e
          exact ArgumentType.u64
        | some p =>
          simp only [atIndex] at eq
          split at eq
          · subst eq
            cases e
          · split at eq <;> subst eq <;> cases e
            · exact intro.weaken (intro.reads.constFormal
                (List.mem_iff_getElem?.mpr ⟨j, atIndex⟩) (by assumption))
            · exact ArgumentType.u64
      · obtain ⟨⟨_, _⟩, _, eq⟩ := List.mem_map.mp member
        subst eq
        cases e
  · split at h
    · rename_i kind
      have eq := List.mem_singleton.mp h
      subst eq
      cases e
      exact reads.constFormal written kind
    · split at h <;> (have eq := List.mem_singleton.mp h; subst eq; cases e)

private theorem constParameter (reads : Readings sc inv) (groups : Introductions sc inv)
    (name : String) : domain sc inv ((constParamTy sc name).getD Ty.u64) := by
  cases get : constParamTy sc name with
  | none => exact ArgumentType.u64
  | some t =>
    obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some get
    cases x <;> dsimp only at e <;> try contradiction
    split at e <;> cases e
    exact constBinder reads groups hx

theorem memberIntro {r i g} (app : memberApp sc r c = .ok (i, g)) :
    (i, g) ∈ introductions sc r := by
  simp only [memberApp] at app
  split at app
  · split at app <;> cases app
    rename_i eq
    rw [eq]
    exact List.mem_cons_self
  · split at app <;> cases app
    rename_i found
    exact List.mem_of_find?_eq_some found

theorem memberGroup {r i g} (h : (i, g) ∈ introductions sc r) :
    ∃ dst, groupScope sc g = some (r, dst) := by
  have ok := (List.mem_filter.mp h).2
  cases e : groupScope sc g with
  | none => simp [e] at ok
  | some pair =>
    obtain ⟨ref, dst⟩ := pair
    simp [e] at ok
    exact ⟨dst, by rw [ok.2]⟩

/-! ## From the selected declarations to the statement inputs -/

/-- A type-name callee is a construction or an interface member. -/
private theorem typeCalleeFormal {sc : NameScope} {pt q member s g}
    (h : typeCallee sc pt q member s = .ok (some (.formal g))) : False := by
  unfold typeCallee at h
  repeat' first
    | contradiction
    | (simp at h; done)
    | split at h

private theorem typeCalleeMember {sc : NameScope} {pt q member s r iface name}
    (h : typeCallee sc pt q member s = .ok (some (.member r iface name))) :
    (iface.kind == .interface) = true ∧ ∃ u cls, lookup sc u = .ok (.target (.decl r iface) cls) := by
  unfold typeCallee at h
  repeat' first
    | contradiction
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq, CalleeIs.member.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨by assumption, _, _, by assumption⟩)
    | split at h

theorem formalWritten {g}
    (h : resolved sc inv pt c = some (.formal g)) : g ∈ sc.d.header.generics := by
  unfold resolved resolveCallee at h
  repeat' first
    | contradiction
    | (cases h <;> exact List.mem_of_find?_eq_some (by assumption))
    | (rename_i found heq
       have e : found = some (.formal g) := h
       subst e
       exact (typeCalleeFormal heq).elim)
    | dsimp only at h
    | split at h

/-! A member and the group that introduces it can be spelled differently.
Both lookups read the same type-name domain of the same record, even
when one of them passes through an alias. -/

section

open Modules (ModId FileId Domain lookupIn)

variable {p : Modules.Program} {m n : ModId} {f : FileId} {x : String} {d : DeclView}
  {pr : Modules.Params} {dom : Domain}

/-- Retain permission to name the module and the actual lookup that
supplied the declaration, also through an alias. -/
def DeclLookup (p : Modules.Program) (m : ModId) (f : FileId) (d : DeclView) :
    Modules.DeclRef → Prop
  | .decl n x => p.mayName m n = true ∧ ∃ k, lookupIn p m f n x k = some d
  | .prel _ => False

private theorem aliasLookup {a : Modules.AliasView} {r : Modules.DeclRef}
    (h : Modules.aliasTarget p m f a = .target (.decl r d)) :
    DeclLookup p m f d r := by
  have found {n x} (ds : List Domain) (get : Modules.aliasDecl p m f n x ds = some d) :
      ∃ k, lookupIn p m f n x k = some d := by
    unfold Modules.aliasDecl at get
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some get)
    exact ⟨k, hk⟩
  have allowed {b : Bool} (h : ¬ (!b) = true) : b = true := by simpa using h
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals refine ⟨allowed (by assumption), ?_⟩
  all_goals first
    | exact found [.typeName] (by assumption)
    | exact found [.callable, .value] (by assumption)

theorem nameLookup {y : String} {r : Modules.DeclRef}
    (h : Modules.resolveName pr p m f dom y = some (.decl r d)) :
    DeclLookup p m f d r := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      exact aliasLookup ht
    · contradiction
  · split at h
    · rename_i decl get
      cases h
      exact ⟨by simp [Modules.Program.mayName], dom,
        by simpa only [lookupIn, beq_self_eq_true, ↓reduceIte] using get⟩
    · split at h <;> cases h

theorem pathLookup {q : Modules.Path} {r : Modules.DeclRef}
    (h : Modules.resolvePath pr p m f dom q = some (.decl r d)) :
    DeclLookup p m f d r := by
  unfold Modules.resolvePath at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact nameLookup h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨_, get, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨by assumption, dom, get⟩

private theorem interfaceLookup (kind : (d.kind == .interface) = true)
    (found : ∃ k, lookupIn p m f n x k = some d) : lookupIn p m f n x .typeName = some d := by
  obtain ⟨k, hk⟩ := found
  have eq : d.kind = .interface := by cases e : d.kind <;> rw [e] at kind <;> first | rfl | cases kind
  simp only [lookupIn] at hk
  have matched := List.find?_some hk
  change (d.name == x && d.kind.domain == k) = true at matched
  have domain := (Bool.and_eq_true_iff.mp matched).2
  rw [eq] at domain
  cases k <;> first | exact hk | cases domain

private theorem memberLookup {r iface name}
    (get : resolved sc inv pt c = some (.member r iface name)) :
    (iface.kind == .interface) = true ∧ ∃ u cls, lookup sc u = .ok (.target (.decl r iface) cls) := by
  unfold resolved resolveCallee at get
  repeat' first
    | contradiction
    | (cases get <;> exact ⟨by assumption, _, _, by assumption⟩)
    | (rename_i found heq
       have e : found = some (.member r iface name) := get
       subst e
       exact typeCalleeMember heq)
    | dsimp only at get
    | split at get

theorem memberScope (res : LookupExtendsResolve) {r iface name g dst src}
    (get : resolved sc inv pt c = some (.member r iface name))
    (group : groupScope sc g = some (r, dst)) (source : scopeOf sc r iface = some src) :
    dst = src := by
  cases r with
  | prel => cases source
  | decl n x =>
    obtain ⟨kind, u, cls, lookupOk⟩ := memberLookup get
    have reg := res sc u _ _ lookupOk
    have result : lookupIn sc.p sc.m sc.f n x .typeName = some iface := by
      apply interfaceLookup kind
      split at reg
      · obtain ⟨_, _, h⟩ := reg
        exact (pathLookup h).2
      · rcases reg with ⟨_, _, h⟩ | ⟨_, h⟩
        · exact (nameLookup h).2
        · cases h
    unfold groupScope at group
    split at group <;> try contradiction
    split at group <;> try contradiction
    rename_i ref decl target
    split at group <;> try contradiction
    rename_i isIface
    obtain ⟨other, scope, e⟩ := Option.map_eq_some_iff.mp group
    cases e
    have same := (interfaceLookup isIface (pathLookup target).2).symm.trans result
    cases Option.some.inj same
    exact Option.some.inj (scope.symm.trans source)

end

private theorem fromCall (reads : Readings sc inv) (groups : Introductions sc inv)
    {i : Nat} (hc : (i, c) ∈ sc.d.writtenCalls)
    (source : ∀ m f d, resolved sc inv (some i) c = some (.source m f d) →
      Readings (NameScope.of sc.pr sc.l3 sc.p m f d) inv)
    (member : ∀ r iface name, resolved sc inv (some i) c = some (.member r iface name) →
      ∀ j g, memberApp sc r c = .ok (j, g) →
      ∀ dst, groupScope sc g = some (r, dst) → ∀ src, scopeOf sc r iface = some src → dst = src) :
    CallSource sc inv (some i) c := by
  apply reads.call hc
  cases e : resolved sc inv (some i) c with
  | none => trivial
  | some callee =>
    cases callee with
    | source m f d =>
      exact fun x hx => (source m f d e).header x (List.mem_append_right _ hx)
    | formal g =>
      exact fun _ hs => reads.formal (formalWritten e) hs
    | member r iface name =>
      intro mem hm j g app src get x hx
      have inside := memberIntro app
      obtain ⟨hg, kind⟩ := fromIntro inside
      obtain ⟨dst, scope⟩ := memberGroup inside
      obtain rfl := member r iface name e j g app dst scope src get
      have same : dst.d = iface := by
        obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp get
        rfl
      rw [← same] at hm
      exact (groups g hg kind r dst scope).member hm x hx
    | _ => trivial

def WritesRoot (stmt : StmtW) (p : PlaceW) : Prop :=
  (∃ a ∈ stmt.exprs.flatMap ExprW.atoms, a = .read p ∨ a = .move p ∨ a = .borrow p) ∨
  ∃ q bare bs rest moved, stmt.kind = .letDestr q bare bs rest p moved

theorem constantRead {i stmt p m n d dst}
    (mem : (i, stmt) ∈ indexed sc.d.stmts) (use : WritesRoot stmt p)
    (lookupOk : lookup sc (placeBaseUse p (some i)) = .ok (.target (.decl (.decl m n) d) .namedConst))
    (target : constantScope sc m n = some dst) : (p.site, dst) ∈ constantSources sc := by
  unfold constantSources
  refine List.mem_flatMap.mpr ⟨(i, stmt), mem, ?_⟩
  dsimp only
  refine List.mem_filterMap.mpr ⟨p, ?_, by simp only [lookupOk, target, Option.map_some]⟩
  rcases use with ⟨a, ha, how⟩ | ⟨q, bare, bs, rest, moved, eq⟩
  · split
    · apply List.mem_cons_of_mem
      rcases how with rfl | rfl | rfl <;> exact List.mem_filterMap.mpr ⟨_, ha, rfl⟩
    · rcases how with rfl | rfl | rfl <;> exact List.mem_filterMap.mpr ⟨_, ha, rfl⟩
  · rw [eq]
    exact List.mem_cons_self

/-- Collect the same occurrences for both the open scope and an
instantiated body, each read in the final typing context. -/
theorem inputsOf
    (params : ∀ x ∈ sc.d.header.params ++ sc.d.header.results, Has P (paramMT sc x))
    (roots : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ p, WritesRoot stmt p →
      Roots P sc (some i) p)
    (suffix : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ e ∈ stmt.exprs,
      ∀ text w s, AtomW.lit text w s ∈ e.atoms → AtomSource P sc (some i) (.lit text w s))
    (calls : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ c, ExprW.call c ∈ stmt.exprs →
      (i, c) ∈ sc.d.writtenCalls → last.sc = sc ∧ last.inv = inv →
      CallFacts P sc inv last (some i) c (resolved sc inv (some i) c))
    (binary : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ op l r site,
      ExprW.infix op l r site ∈ stmt.exprs → last.sc = sc ∧ last.inv = inv → ∀ x y,
      ((atomTy last (some i) l).run {}).1 = some (.owned x) →
      ((atomTy last (some i) r).run {}).1 = some (.owned y) →
      P x → P y → ∀ ctx t, opRowType inv ctx op [] [x, y] = some t → P t) :
    Inputs P sc inv last := by
  refine ⟨params, ?_, ?_⟩
  · intro i stmt mem e he ctx
    constructor
    · intro a ha
      have atom : a ∈ stmt.exprs.flatMap ExprW.atoms := List.mem_flatMap.mpr ⟨e, he, ha⟩
      cases a with
      | lit => exact suffix i stmt mem e he _ _ _ ha
      | read p => exact roots i stmt mem p (.inl ⟨_, atom, .inl rfl⟩)
      | move p => exact roots i stmt mem p (.inl ⟨_, atom, .inr (.inl rfl)⟩)
      | borrow p => exact roots i stmt mem p (.inl ⟨_, atom, .inr (.inr rfl)⟩)
    · rintro c rfl
      exact calls i stmt mem c he (List.mem_flatMap.mpr ⟨(i, stmt), mem,
        List.mem_map.mpr ⟨c, (TypingState.call_iff stmt c).mpr he, rfl⟩⟩) ctx
    · rintro op l r site rfl
      exact binary i stmt mem op l r site he ctx
  · intro i stmt mem q bare bs rest src moved eq
    exact roots i stmt mem src (.inr ⟨q, bare, bs, rest, moved, eq⟩)

/-- The inputs of an open declaration. The callers give the results of its
operations and prelude calls. -/
private theorem inputs (decls : Declarations inv)
    (reads : Readings sc inv) (groups : Introductions sc inv)
    (constants : ∀ s dst, (s, dst) ∈ constantSources sc → ∀ m n, constantScope sc m n = some dst →
      Readings dst inv ∧ dst.d.header.generics = [])
    (calls : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ c, ExprW.call c ∈ stmt.exprs →
      (i, c) ∈ sc.d.writtenCalls → last.sc = sc ∧ last.inv = inv →
      CallFacts (domain sc inv) sc inv last (some i) c (resolved sc inv (some i) c))
    (binary : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ op l r site,
      ExprW.infix op l r site ∈ stmt.exprs → last.sc = sc ∧ last.inv = inv → ∀ x y,
      ((atomTy last (some i) l).run {}).1 = some (.owned x) →
      ((atomTy last (some i) r).run {}).1 = some (.owned y) →
      domain sc inv x → domain sc inv y →
      ∀ ctx t, opRowType inv ctx op [] [x, y] = some t → domain sc inv t) :
    Inputs (domain sc inv) sc inv last := by
  have roots (i : Nat) (stmt : StmtW) (mem : (i, stmt) ∈ indexed sc.d.stmts)
      (p : PlaceW) (use : WritesRoot stmt p) : Roots (domain sc inv) sc (some i) p := by
    refine ⟨fun n => (domainRules sc decls).target (constParameter reads groups n), ?_⟩
    intro m n d get t ty
    obtain ⟨dst, target, read⟩ := Option.bind_eq_some_iff.mp ty
    obtain rfl := declaredTy_some read
    obtain ⟨other, none⟩ := constants _ dst (constantRead mem use get target) m n target
    exact (domainRules sc decls).target (closed none other.constant)
  exact inputsOf reads.header roots (fun _ _ pos _ he _ _ _ ha => reads.suffix pos he ha) calls binary

/-- The rows give the result of an infix operation. -/
private theorem rowBinary (decls : Declarations inv) {op : String} {x y t : Ty} {ctx : List Bound}
    (left : domain sc inv x) (right : domain sc inv y)
    (get : opRowType inv ctx op [] [x, y] = some t) : domain sc inv t := by
  refine RootRows.operation argumentBuilders decls.1 get (by simp) ?_
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact left
  · exact right

/-! ## Reading the original module reports -/

theorem RecordAt.header {dst : NameScope} (src : RecordAt sc dst) (fmt : CompleteRecords sc.p) :
    SourceRecord.genericHeader dst.d = true ∧
      (dst.d.bindsTo.isSome = true → dst.d.kind = .binding) := by
  obtain ⟨m, _, f, d, mem, rfl⟩ := src
  unfold moduleDecls at mem
  obtain ⟨file, _, atFile⟩ := List.mem_flatMap.mp mem
  obtain ⟨decl, hd, e⟩ := List.mem_map.mp atFile
  change (file, decl) = (f, d) at e
  obtain ⟨hf, he⟩ := Prod.mk.inj e
  subst file
  subst decl
  have shape := fmt f d hd
  simp only [SourceRecord.shape, Bool.and_eq_true] at shape
  refine ⟨shape.1.1.1.1.1.1.1.1.1, ?_⟩
  have binding := shape.1.1.1.1.2
  change d.bindsTo.isSome = true → d.kind = .binding
  intro has
  rw [has] at binding
  cases k : d.kind <;> rw [k] at binding <;> first | rfl | cases binding

theorem RecordAt.genericKinds {dst : NameScope} (src : RecordAt sc dst)
    (fmt : CompleteRecords sc.p) (kind : (dst.d.kind == .interface) = true) :
    ∀ h ∈ dst.d.header.generics,
      h.kind = "" ∨ h.kind = "const" ∨ h.kind = "fn" ∨ h.kind = "interface" := by
  have ok := (src.header fmt).1
  have eq : dst.d.kind = .interface := by
    cases k : dst.d.kind <;> rw [k] at kind <;> first | rfl | cases kind
  rw [SourceRecord.genericHeader, eq] at ok
  intro h hh
  have valid := List.all_eq_true.mp ok h hh
  unfold SourceRecord.genericParam at valid
  split at valid <;> first | contradiction | grind only

theorem RecordAt.noGenerics {dst : NameScope} (src : RecordAt sc dst)
    (fmt : SourceFormat sc.p) (kind : dst.d.kind = .constDecl ∨ dst.d.bindsTo.isSome = true) :
    dst.d.header.generics = [] := by
  obtain ⟨ok, binding⟩ := src.header fmt.shape
  rcases kind with eq | has
  · rw [SourceRecord.genericHeader, eq] at ok
    exact List.isEmpty_iff.mp ok
  · rw [SourceRecord.genericHeader, binding has] at ok
    exact List.isEmpty_iff.mp ok

theorem constantRecord {dst : NameScope} {m n}
    (target : constantScope sc m n = some dst) (selected : dst.m ∈ sc.p.unitModules) :
    RecordAt sc dst ∧ dst.d.kind = .constDecl := by
  unfold constantScope inventoryScope at target
  cases he : (Modules.inventory sc.p m).find? (fun (_, d) => d.name == n && d.kind == .constDecl) with
  | none => simp [he] at target
  | some fd =>
    obtain ⟨f, d⟩ := fd
    have mem : (f, d) ∈ moduleDecls sc.p m :=
      (List.mem_filter.mp (List.mem_of_find?_eq_some he)).1
    have eq : NameScope.of sc.pr sc.l3 sc.p m f d = dst := by simpa [he] using target
    subst dst
    have found := List.find?_some he
    change (d.name == n && d.kind == .constDecl) = true at found
    have kind := (Bool.and_eq_true_iff.mp found).2
    refine ⟨⟨m, selected, f, d, mem, rfl⟩, ?_⟩
    change d.kind = .constDecl
    cases k : d.kind <;> rw [k] at kind <;> first | rfl | cases kind

theorem callRecord {u i m f d} (v : Selection.InUnit u sc)
    (hc : (i, c) ∈ sc.d.writtenCalls)
    (get : resolved sc (Inventory.ofProgram sc.pr sc.l3 sc.p) (some i) c = some (.source m f d)) :
    RecordAt sc (NameScope.of sc.pr sc.l3 sc.p m f d) := by
  obtain ⟨home, file, decl⟩ := Selection.callee
    (cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) (pt := some i)
    (c := c) (m := m) (f := f) (d := d) v (Selection.written_callee hc) get
  refine ⟨m, ?_, f, d, ?_, rfl⟩
  · simp only [Modules.Program.unitModules, v.formed]
    exact home
  · exact List.mem_flatMap.mpr ⟨f, file, List.mem_map.mpr ⟨d, decl, rfl⟩⟩

theorem groupRecord {g : Generic} {r dst} (origin : RecordAt sc sc)
    (hg : g ∈ sc.d.header.generics) (get : groupScope sc g = some (r, dst)) :
    RecordAt sc dst := by
  obtain ⟨_, v⟩ := origin.selected
  have other := v.member hg get
  unfold groupScope at get
  split at get <;> try contradiction
  split at get <;> try contradiction
  split at get <;> try contradiction
  obtain ⟨_, source, eq⟩ := Option.map_eq_some_iff.mp get
  cases eq
  exact origin.follow source other

/-- A written const argument elaborates in its source's scope within the
receiving declaration's const parameters, and that source is a declaration
of the unit. This reads the inventory, the module reports and the const
sources alone, with no typing input (#1318). -/
theorem writtenConst_of (lr : LookupByRoleOnly) (unique : LookupUnique)
    (consts : ConstArgumentSources) (inventory : InventorySources)
    (reports : ModuleReportSources)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    (slot : ConstSlot) (ty : Ty) (written : WrittenConst (NameScope.of pr l3 p m f d) slot ty) :
    (∃ a, elabConst slot.source slot.point slot.sites.argument slot.value = .ok a ∧
      ConstScoped (ncOf (NameScope.of pr l3 p m f d)) a) ∧
    ∃ n ∈ p.unitModules, ∃ file decl, (file, decl) ∈ moduleDecls p n ∧
      slot.source = NameScope.of pr l3 p n file decl := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  have original := reports pr l3 sel p u passed
  have scopes := (inventory.2 pr l3 sel p u passed).2.2.2
  have current : RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have known (dst : NameScope) (src : RecordAt sc dst) :
      CheckedScope dst inv ∧ ConstLookups dst [] := by
    obtain ⟨n, hn, file, decl, mem, rfl⟩ := src
    have checked := ((scopes n hn).2.2 file decl mem).2
    have names := (consts pr l3 p n hn file decl mem).1
    rw [(original n hn).2.staged] at names
    exact ⟨checked, names⟩
  have sources (dst : NameScope) (selected : RecordAt sc dst)
      (src : dst = sc ∨ dst.d.bindsTo.isSome = true) :
      CheckedScope dst inv ∧ ConstLookups dst [] ∧ ncOf dst ≤ ncOf sc := by
    obtain ⟨checked, names⟩ := known dst selected
    refine ⟨checked, names, ?_⟩
    by_cases eq : dst = sc
    · exact Nat.le_of_eq (congrArg ncOf eq)
    · have empty := selected.noGenerics passed.source (.inr (src.resolve_left eq))
      unfold ncOf
      rw [empty]
      exact Nat.zero_le _
  exact writtenConstSource (inv := inv) lr unique current sources slot ty written

/-- An introduced interface declares one const parameter for each const
binder its introduction writes [FN-3]. Read from the group checks of the
two declarations' reports (#1318). -/
theorem introducedConstCount (reports : ModuleReportSources)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {g : Generic} {r dst} (hg : g ∈ d.header.generics)
    (get : groupScope (NameScope.of pr l3 p m f d) g = some (r, dst)) :
    ncOf dst = (g.binders.filter (!Modules.isTypeId ·)).length := by
  let sc := NameScope.of pr l3 p m f d
  have original := reports pr l3 sel p u passed
  have current : RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have groups (x : NameScope) (rec : RecordAt sc x) : groupFaults x x.d = [] := by
    obtain ⟨n, hn, file, decl, mem, rfl⟩ := rec
    exact (argumentChecks ((original n hn).2.declarations file decl mem).arguments).1
  have src := groupRecord current hg get
  obtain ⟨_, _, _, iface⟩ := groupDecl get
  have legal := src.genericKinds passed.source.shape iface
  obtain ⟨params, len, kinds⟩ := groupInputs (groups sc current) hg get legal (groups dst src)
  exact (binderLengths params len kinds).2

/-- Each introduced interface is read in its own declaration, which
carries the same checks as the introducing one. -/
private theorem introductions (origin : RecordAt sc sc) (fmt : SourceFormat sc.p)
    (reads : Readings sc inv) (known : ∀ dst, RecordAt sc dst → Readings dst inv) :
    Introductions sc inv := by
  intro g hg kind r dst get
  have src := groupRecord origin hg get
  obtain ⟨_, _, _, iface⟩ := groupDecl get
  have legal := src.genericKinds fmt.shape iface
  have other := known dst src
  obtain ⟨params, len, kinds⟩ := groupInputs reads.groups hg get legal other.groups
  obtain ⟨nt, nc⟩ := binderLengths params len kinds
  rw [← boundsLength] at nt
  exact ⟨hg, kind, other, nt, nc⟩

/-- Close the inputs over the declarations a scope reads: its constants,
its callees and the interfaces it introduces. -/
private theorem inputsAt (res : LookupExtendsResolve) (origin : RecordAt sc sc)
    (fmt : SourceFormat sc.p) (inventory : inv = Inventory.ofProgram sc.pr sc.l3 sc.p)
    (decls : Declarations inv) (known : ∀ dst, RecordAt sc dst → Readings dst inv)
    (calls : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ c, ExprW.call c ∈ stmt.exprs →
      last.sc = sc ∧ last.inv = inv → CallSource sc inv (some i) c →
      CallFacts (domain sc inv) sc inv last (some i) c (resolved sc inv (some i) c))
    (binary : ∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ op l r site,
      ExprW.infix op l r site ∈ stmt.exprs → last.sc = sc ∧ last.inv = inv → ∀ x y,
      ((atomTy last (some i) l).run {}).1 = some (.owned x) →
      ((atomTy last (some i) r).run {}).1 = some (.owned y) →
      domain sc inv x → domain sc inv y →
      ∀ ctx t, opRowType inv ctx op [] [x, y] = some t → domain sc inv t) :
    Inputs (domain sc inv) sc inv last := by
  subst inventory
  obtain ⟨_, v⟩ := origin.selected
  have reads := known sc origin
  have groups := introductions origin fmt reads known
  refine inputs decls reads groups ?_ (fun i stmt pos c he hc ctx => calls i stmt pos c he ctx ?_) binary
  · intro s dst mem n name target
    obtain ⟨src, kind⟩ := constantRecord (sc := sc) target (by
      simp only [Modules.Program.unitModules, v.formed]
      exact (v.constant mem).home)
    exact ⟨known dst src, src.noGenerics fmt (.inl kind)⟩
  · refine fromCall reads groups hc ?_ (fun _ _ _ get _ _ _ _ group _ src => memberScope res get group src)
    intro n file decl get
    exact known _ (callRecord v hc get)

/-- An accepted declaration's values lie in its scope, where the rows of the
operation table and the prelude signatures keep the types it writes there.
`ViewProof.value_domain` proves that they do. The checks of the unit's own
declarations are the only application checks read. -/
theorem valuesOf (encoding : ArgumentEncoding) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (res : LookupExtendsResolve) (inventory : InventorySources)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u) (applications : UnitApplications pr l3 p)
    (decls : Declarations (Inventory.ofProgram pr l3 p)) (pass : ArgumentsPass pr l3 p)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    let sc := NameScope.of pr l3 p m f d
    let inv := Inventory.ofProgram pr l3 p
    let last := (typeDecl sc inv).2
    (∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ c, ExprW.call c ∈ stmt.exprs →
      last.sc = sc ∧ last.inv = inv →
      (∀ xs, (expandArgs sc (some i) c.site c.targs).1 = some xs →
        (∀ u ∈ XArg.types xs, domain sc inv u) ∧ ∀ a ∈ XArg.consts xs, ConstScoped (ncOf sc) a) →
      (∀ name, resolved sc inv (some i) c = some (.op name) →
        CallFacts (domain sc inv) sc inv last (some i) c (some (.op name))) ∧
      ∀ name, resolved sc inv (some i) c = some (.prelude name) →
        CallFacts (domain sc inv) sc inv last (some i) c (some (.prelude name))) →
    (∀ i stmt, (i, stmt) ∈ indexed sc.d.stmts → ∀ op l r site,
      ExprW.infix op l r site ∈ stmt.exprs → last.sc = sc ∧ last.inv = inv → ∀ x y,
      ((atomTy last (some i) l).run {}).1 = some (.owned x) →
      ((atomTy last (some i) r).run {}).1 = some (.owned y) →
      domain sc inv x → domain sc inv y →
      ∀ ctx t, opRowType inv ctx op [] [x, y] = some t → domain sc inv t) →
    ∀ t, ValueType last t → domain sc inv t := by
  intro sc inv last supply binary
  have scopes := (inventory.2 pr l3 sel p u passed).2.2.2
  have current : RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have known (dst : NameScope) (src : RecordAt sc dst) : Readings dst inv := by
    obtain ⟨n, hn, file, decl, mem, rfl⟩ := src
    exact readings encoding (applications n hn file decl mem) unique lr
      ((scopes n hn).2.2 file decl mem).2 pass passed.source decls
  refine values (domainRules sc decls)
    (inputsAt res current passed.source rfl decls known (fun i stmt pos c he ctx source => ?_) binary)
  obtain ⟨op, prel⟩ := supply i stmt pos c he ctx fun xs read =>
    have ok := projection (φ := []) (fitsOf source.params read) (by simp)
    ⟨ok.types, ok.consts⟩
  exact source.factsOf op prel

/-- All three conclusions concern the original declaration. The only
TYPE-9 input from part 4 is the absence of a rejection. -/
theorem ofReports (ea : ExpandedArguments) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (res : LookupExtendsResolve)
    (decides : PlacementDecides) (consts : ConstArgumentSources)
    (inventory : InventorySources) (reports : ModuleReportSources) (verdicts : ModuleVerdictSources)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u)
    (prelude : PreludeSignatureTypes)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    ScopeTypes (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p) := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  obtain ⟨decls, pass⟩ := (verdicts pr l3 sel p u passed).1
  have original := reports pr l3 sel p u passed
  have scopes := (inventory.2 pr l3 sel p u passed).2.2.2
  have current : RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have known (dst : NameScope) (src : RecordAt sc dst) :
      Readings dst inv ∧ CheckedScope dst inv ∧ ConstLookups dst [] := by
    obtain ⟨n, hn, file, decl, mem, rfl⟩ := src
    have checked := ((scopes n hn).2.2 file decl mem).2
    have names := (consts pr l3 p n hn file decl mem).1
    rw [(original n hn).2.staged] at names
    exact ⟨readings ea.2.2.2.2.2 (applicationOf ea checked) unique lr checked pass passed.source decls, checked, names⟩
  have reads := (known sc current).1
  have localInputs : Inputs (domain sc inv) sc inv (typeDecl sc inv).2 :=
    inputsAt res current passed.source rfl decls (fun dst src => (known dst src).1)
      (fun _ _ _ _ _ _ source => source.facts decls prelude)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ left right _ _ get => rowBinary decls left right get
  have typed := values (domainRules sc decls) localInputs
  have clear := ((original m hm).2.declarations f d hd).type9
  have valid := questions decls localInputs reads.field
    (rawExchangeSources_of ea verdicts pr l3 sel p u passed m hm f d hd)
  refine ⟨typed, placements decides decls (fun q s mem => valid (q, s) mem) clear,
    writtenConst (inv := inv) lr unique current ?_⟩
  intro dst selected src
  by_cases eq : dst = sc
  · rw [eq]
    exact ⟨(known sc current).2.1, (known sc current).2.2, Nat.le_refl _⟩
  · have binding := src.resolve_left eq
    have empty := selected.noGenerics passed.source (.inr binding)
    obtain ⟨_, checked, names⟩ := known _ selected
    refine ⟨checked, names, ?_⟩
    unfold ncOf
    rw [empty]
    exact Nat.zero_le _

/-- A const parameter, written or introduced, has a type in its
declaration's domain. This reads the declaration checks alone, with no
typing input, so the value proof can use it at any defined instance. -/
theorem constParamDomain (encoding : ArgumentEncoding) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (inventory : InventorySources) {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u)
    (decls : Declarations (Inventory.ofProgram pr l3 p)) (pass : ArgumentsPass pr l3 p)
    (applications : UnitApplications pr l3 p)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) (name : String) :
    domain (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)
      ((constParamTy (NameScope.of pr l3 p m f d) name).getD Ty.u64) := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  have scopes := (inventory.2 pr l3 sel p u passed).2.2.2
  have current : RecordAt sc sc := ⟨m, hm, f, d, hd, rfl⟩
  have known (dst : NameScope) (src : RecordAt sc dst) : Readings dst inv := by
    obtain ⟨n, hn, file, decl, mem, rfl⟩ := src
    have checked := ((scopes n hn).2.2 file decl mem).2
    exact readings encoding (applications n hn file decl mem) unique lr checked pass passed.source decls
  have reads := known sc current
  exact constParameter reads (introductions current passed.source reads known) name

end Scope
end Kernel.L3

namespace Kernel

/-- Piece 11.5. Concurrent pieces supply their statements. No type or
placement conclusion is required of the source records. -/
theorem scopeTypeSources_of (ea : ExpandedArguments) (unique : LookupUnique)
    (lr : LookupByRoleOnly) (res : LookupExtendsResolve) (decides : PlacementDecides)
    (consts : ConstArgumentSources) (inventory : InventorySources)
    (reports : ModuleReportSources) (verdicts : ModuleVerdictSources)
    (prelude : PreludeSignatureTypes) : ScopeTypeSources := by
  intro pr l3 sel p u passed
  exact fun _ hm _ _ hd =>
    L3.Scope.ofReports ea unique lr res decides consts inventory reports verdicts
      passed prelude hm hd

end Kernel
