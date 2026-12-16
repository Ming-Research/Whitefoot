import Whitefoot.TypeProof.Typing
import Whitefoot.TypeProof.TypingState
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.Generated
import Whitefoot.StatementsL3

/-! # The types in a declaration's scope (piece 11, part 5) -/

namespace Kernel.L3

variable {inv : Inventory} {ctx : List Bound} {nc : Nat} {t : Ty}

theorem ArgumentType.unit : ArgumentType inv ctx nc .unit := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs]

theorem ArgumentType.u64 : ArgumentType inv ctx nc Ty.u64 := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.u64, Ty.paramsIn, Ty.namedIn, Ty.withArgs] <;> rfl

theorem ArgumentType.param {k : Nat} (hk : k < ctx.length) : ArgumentType inv ctx nc (.param k) := by
  simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, hk]

theorem ArgumentType.named {id : DeclId} {ts : List Ty} {cs : List CArg}
    (arity : Arity inv id ts cs) (args : ∀ u ∈ ts, ArgumentType inv ctx nc u)
    (consts : ∀ a ∈ cs, ConstScoped nc a) : ArgumentType inv ctx nc (.named id ts cs) :=
  ⟨applied_named.mpr ⟨arity, fun u hu => (args u hu).1⟩,
    scoped_named.mpr ⟨fun u hu => (args u hu).2, consts⟩⟩

theorem ArgumentType.bool (program : ProgramInventory inv) : ArgumentType inv ctx nc Ty.bool := by
  obtain ⟨own, eq⟩ := program
  let d : Decl := { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }
  refine ArgumentType.named ⟨d, ?_, rfl, .inl rfl⟩ (by simp) (by simp)
  unfold Inventory.find?
  rw [eq]
  rfl

theorem ArgumentType.run {b : Bool} : ArgumentType inv ctx nc (.run b t) ↔ ArgumentType inv ctx nc t :=
  and_congr applied_run scoped_run

theorem ArgumentType.element (h : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc ((elementType inv t).getD .unit) := by
  unfold elementType
  split
  · exact ⟨(applied_named.mp h.1).2 _ List.mem_cons_self,
      (scoped_named.mp h.2).1 _ List.mem_cons_self⟩
  · exact ArgumentType.run.mp h
  · exact ArgumentType.unit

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

theorem field {name : String} {variant : Option String} {u : Ty} {ro : Bool} {owner : DeclId}
    (decls : Declarations inv) (h : ArgumentType inv ctx nc t)
    (get : fieldOf inv t name variant = some (u, ro, owner)) : ArgumentType inv ctx nc u := by
  cases t with
  | named id ts cs =>
    obtain ⟨⟨d, hd, nt, hc⟩, args⟩ := applied_named.mp h.1
    obtain ⟨types, consts⟩ := scoped_named.mp h.2
    simp only [fieldOf, hd, Option.bind_some] at get
    obtain ⟨f, found, e⟩ := Option.map_eq_some_iff.mp get
    cases e
    have hf : f ∈ d.allFields := by
      have mem := List.mem_of_find?_eq_some found
      rw [Decl.allFields, List.mem_append]
      cases variant with
      | none => exact .inl mem
      | some v =>
        cases ev : d.variants.find? (fun x => x.name == v) with
        | none => simp [ev] at mem
        | some x =>
          exact .inr (List.mem_flatMap.mpr ⟨x, List.mem_of_find?_eq_some ev, by simpa [ev] using mem⟩)
    rcases hc with count | ⟨rfl, form⟩
    · obtain ⟨ap, scope⟩ := decls.2.2.2 _ d (find_mem hd) f hf
      rw [← nt, ← count] at scope
      exact ⟨ap.subst args cs, scope.subst types consts⟩
    · rw [runtimeField decls.1 form hd hf]
      exact ArgumentType.u64
  | _ => cases get

/-- Include the referent while following a reference. A referent can
become the type of a value through a place step. -/
def Mode (inv : Inventory) (ctx : List Bound) (nc : Nat) : MT → Prop
  | .owned u | .ref (.one u) | .ref (.run _ u) => ArgumentType inv ctx nc u

theorem paramMode {sc : NameScope} {x : Param}
    (h : ArgumentType inv ctx nc (elabTy! sc none x.ty)) : Mode inv ctx nc (paramMT sc x) := by
  unfold paramMT
  generalize elabTy! sc none x.ty = u at *
  split
  · cases u <;> first | exact h | exact ArgumentType.run.mp h
  · exact h

variable {ts : List Ty} {cs : List CArg}

theorem modeSubst {m : MT} {src : List Bound} {n : Nat} (h : Mode inv src n m)
    (nt : src.length = ts.length) (nconst : n = cs.length)
    (args : ∀ u ∈ ts, ArgumentType inv ctx nc u) (consts : ∀ a ∈ cs, ConstScoped nc a) :
    Mode inv ctx nc (m.subst ts cs) := by
  have sub (u : Ty) (hu : ArgumentType inv src n u) : ArgumentType inv ctx nc (u.subst ts cs) := by
    have scope := hu.2
    rw [nt, nconst] at scope
    exact ⟨hu.1.subst (fun x hx => (args x hx).1) cs, scope.subst (fun x hx => (args x hx).2) consts⟩
  cases m with
  | owned u => exact sub u h
  | ref k => cases k <;> exact sub _ h

theorem signatureMode {pr : Modules.Params} {l3 : L3Params} {n : String} {sig : Modules.Sig}
    (h : SignatureTypes inv pr l3 n sig) (x : Param) (hx : x ∈ sig.params ++ sig.results) :
    let sc := preludeScope pr l3 n sig
    Mode inv (boundsOf sc sc.d) (constBinders sig.generics).length (paramMT sc x) := by
  obtain ⟨u, ok, hu⟩ := h x hx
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

theorem lengths {xs : List XArg} (agree : kindsAgree (expandParams sc sc.d.header.generics) xs = true) :
    (boundsOf sc sc.d).length = (XArg.types xs).length ∧ ncOf sc = (XArg.consts xs).length := by
  have params (ps : List XParam) :
      (ps.map kindOf).count .ty = (ps.map XParam.kind).count "type" ∧
      (ps.map kindOf).count .const = (ps.map XParam.kind).count "const" := by
    induction ps with
    | nil => exact ⟨rfl, rfl⟩
    | cons p ps ih =>
      cases p <;> simp only [List.map_cons, List.count_cons, ih.1, ih.2, kindOf, XParam.kind] <;>
        exact ⟨rfl, rfl⟩
  have actuals :
      (xs.map XArg.kind).count "type" = (XArg.types xs).length ∧
      (xs.map XArg.kind).count "const" = (XArg.consts xs).length := by
    clear agree
    unfold XArg.types XArg.consts
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      cases x <;> simp only [List.map_cons, List.count_cons, ih.1, ih.2, XArg.kind,
        List.filterMap_cons, List.length_cons] <;> exact ⟨rfl, rfl⟩
  have nt : (header sc).count .ty = (boundsOf sc sc.d).length := PartTypes.header_types sc
  unfold kindsAgree at agree
  have eq := beq_iff_eq.mp agree
  rw [← nt, ← nconst, header, (params _).1, (params _).2, eq]
  exact actuals

/-- Only the type and const projections enter a signature substitution. -/
def Fits (sc : NameScope) (inv : Inventory) : XArg → Prop
  | .ty t => domain sc inv t
  | .c a => ConstScoped (ncOf sc) a
  | _ => True

structure Actuals (sc : NameScope) (inv : Inventory) (ts : List Ty) (cs : List CArg) : Prop where
  types : ∀ t ∈ ts, domain sc inv t
  consts : ∀ a ∈ cs, ConstScoped (ncOf sc) a

theorem projection {xs : List XArg} (ok : ∀ x ∈ xs, Fits sc inv x) :
    Actuals sc inv (XArg.types xs) (XArg.consts xs) := by
  constructor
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

theorem instantiate {dst : NameScope} {xs : List XArg} {m : MT} (hm : modes dst inv m)
    (agree : kindsAgree (expandParams dst dst.d.header.generics) xs = true)
    (ok : ∀ x ∈ xs, Fits sc inv x) :
    modes sc inv (m.subst (XArg.types xs) (XArg.consts xs)) := by
  obtain ⟨nt, n⟩ := lengths (sc := dst) agree
  exact modeSubst hm nt n (projection ok).types (projection ok).consts

/-! ## The written items of one declaration -/

private theorem constScope {n : Nat} {a : CArg} (h : constInScope n a = true) : ConstScoped n a := by
  induction a with
  | op _ _ _ left right =>
    rw [constInScope, Bool.and_eq_true] at h
    exact And.intro (left h.1) (right h.2)
  | param => exact of_decide_eq_true h
  | _ => trivial

structure Items (sc : NameScope) (inv : Inventory) : Prop where
  expand : ∀ pt s w, WrittenItem sc pt s w → ∃ as, Expands sc pt s [referentBody sc pt s w] as
  full : ∀ s a, ArgumentUse sc s a → fullArgument sc (header sc) a = true
  valid : ∀ s a, ArgumentUse sc s a → ∀ u, typePart a = some u → domain sc inv u

theorem items (ea : ExpandedArguments) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (checked : CheckedScope sc inv) : Items sc inv := by
  obtain ⟨hm, hd, source, _, clean, eq⟩ := checked
  have application := (ea.1 sc.pr sc.l3 sc.p sc.m hm clean).2 _ _ hd
  rw [← source] at application
  obtain ⟨written, _, full, valid⟩ := application.1 pass
  refine ⟨written, full, ?_⟩
  intro site a ha u hu
  have h := valid site a (.inr ha) a (.self _) u hu
  rw [nconst] at h
  exact eq.symm ▸ h

theorem Items.body (items : Items sc inv) (ea : ExpandedArguments)
    {w : TyW} (written : WrittenItem sc pt s w) :
    ∃ xs, expandItem sc pt s (referentBody sc pt s w) = .ok xs ∧ ∀ x ∈ xs, Fits sc inv x := by
  obtain ⟨as, exp⟩ := items.expand pt s w written
  have use (a : Argument) (ha : a ∈ as) : ArgumentUse sc s a :=
    .inr (.inl ⟨pt, w, written, as, exp, ha⟩)
  obtain ⟨_, faithful⟩ := ea.2.2.2.2.2
  obtain ⟨xs, ok, types, consts, _⟩ := faithful.2.2.2.2.1 _ _ _ _ _ exp
  cases read : expandItem sc pt s (referentBody sc pt s w) with
  | error e =>
    simp only [expandArgs, List.map_cons, List.map_nil, read] at ok
    cases ok
  | ok ys =>
    have same : expandArgs sc pt s [referentBody sc pt s w] = (some ys, []) := by
      simp only [expandArgs, List.map_cons, List.map_nil, read]
      change (some (ys ++ []), []) = _
      rw [List.append_nil]
    rw [same] at ok
    have e : ys = xs := Option.some.inj (congrArg Prod.fst ok)
    subst ys
    refine ⟨_, rfl, ?_⟩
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
      have full := items.full s _ (use _ (GeneratedProof.constant_mem ha))
      rw [fullArgument, nconst] at full
      exact constScope full
    | _ => trivial

/-! ## The state threaded through the place and statement walks -/

open TypingState (Returns returnsBind returnsPure returnsAfter returnsYield Next)
open Modules (PlaceW AtomW ExprW CallW StmtW indexed)

variable {α β : Type} {cx : TCtx}

def WhenSome (P : α → Prop) : Option α → Prop
  | none => True
  | some x => P x

theorem loop {xs : List α} {start : β} {f : α → β → TM (ForInStep β)} {P : β → Prop}
    (init : P start) (step : ∀ x ∈ xs, ∀ y, P y → Returns (f x y) (Next P)) :
    Returns (forIn xs start f) P := by
  induction xs generalizing start with
  | nil => rw [List.forIn_nil]; exact returnsPure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine returnsBind (step x List.mem_cons_self start init) fun r hr => ?_
    cases r with
    | done => exact False.elim hr
    | yield y => exact ih hr fun a ha => step a (List.mem_cons_of_mem _ ha)

abbrev Locals := List ((String × Point × ScopeKey) × LocalTy)
def Valid (sc : NameScope) (inv : Inventory) (ls : Locals) : Prop :=
  ∀ x ∈ ls, modes sc inv x.2.mt

theorem Valid.append {ls more} (l : Valid sc inv ls) (r : Valid sc inv more) :
    Valid sc inv (ls ++ more) :=
  fun x hx => (List.mem_append.mp hx).elim (l x) (r x)

theorem Valid.one {k v} (h : modes sc inv (LocalTy.mt v)) : Valid sc inv [(k, v)] := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact h

private theorem Valid.lookup {ls : Locals} (ok : Valid sc inv ls) {k v}
    (h : ls.lookup k = some v) : modes sc inv v.mt := by
  induction ls with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨key, lt⟩ := x
    rw [List.lookup] at h
    split at h
    · cases h
      exact ok (key, lt) List.mem_cons_self
    · exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) h

/-- Place roots read a const binder of this header or an actual
named-constant declaration. All other roots are in the local table. -/
structure Roots (sc : NameScope) (inv : Inventory) (pt : Point) (p : PlaceW) : Prop where
  param : ∀ name, domain sc inv ((constParamTy sc name).getD Ty.u64)
  item : ∀ m n d, lookup sc (placeBaseUse p pt) = .ok (.target (.decl (.decl m n) d) .namedConst) →
    ∀ t, namedConstTy sc m n = some t → domain sc inv t

private abbrev PlaceAcc := PlaceTy × Bool × Nat
private def placeOK (sc : NameScope) (inv : Inventory) (acc : PlaceAcc) : Prop :=
  modes sc inv acc.1.mt

set_option maxHeartbeats 3000000 in
theorem place {p : PlaceW} {writing : Bool} (decls : Declarations cx.inv)
    (roots : Roots cx.sc cx.inv pt p) (locals : Valid cx.sc cx.inv cx.locals) :
    Returns (placeTy cx pt p writing) (WhenSome fun pl => modes cx.sc cx.inv pl.mt) := by
  unfold placeTy
  dsimp only
  split
  · exact returnsAfter fun _ => returnsPure True.intro
  rename_i found get
  split
  · exact returnsPure True.intro
  rename_i start initial
  have base : modes cx.sc cx.inv start.mt := by
    split at initial
    · split at initial
      · cases initial
        exact roots.param _
      · split at initial
        · rename_i lt hlt
          cases initial
          exact locals.lookup hlt
        · cases initial
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp initial
      exact roots.item _ _ _ get u hu
    · cases initial
  refine returnsBind (loop (P := placeOK cx.sc cx.inv) base ?_) ?_
  · rintro step _ ⟨⟨mt, root, writable⟩, ok, k⟩ valid
    change modes cx.sc cx.inv mt at valid
    dsimp only
    split
    · split
      all_goals repeat' first
        | with_reducible refine returnsYield ?_
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | exact valid
        | exact ArgumentType.u64
        | exact ArgumentType.run.mpr valid
        | exact ArgumentType.run.mp valid
        | exact ArgumentType.element valid
        | exact ArgumentType.run.mpr (ArgumentType.element valid)
        | exact ArgumentType.run.mpr (ArgumentType.run.mp valid)
        | (refine field decls valid ?_; assumption)
        | dsimp only [Next, placeOK]
        | split
    · exact returnsPure valid
  · rintro ⟨pl, ok, k⟩ h
    apply returnsPure
    split
    · exact h
    · exact True.intro

def AtomSource (sc : NameScope) (inv : Inventory) (pt : Point) : AtomW → Prop
  | .lit _ w site => ∀ u, elabTy sc pt site w = .ok u → domain sc inv u
  | .read p | .move p | .borrow p => Roots sc inv pt p

private theorem suffix {w : TyW} (source : ∀ u, elabTy cx.sc pt s w = .ok u → domain cx.sc cx.inv u) :
    Returns (cx.elab pt s w) (WhenSome (domain cx.sc cx.inv)) := by
  unfold TCtx.elab
  split
  · exact returnsPure (source _ (by assumption))
  · exact returnsAfter fun _ => returnsPure True.intro
  · exact returnsPure True.intro

set_option maxHeartbeats 800000 in
theorem atom {a : AtomW} (decls : Declarations cx.inv) (locals : Valid cx.sc cx.inv cx.locals)
    (source : AtomSource cx.sc cx.inv pt a) :
    Returns (atomTy cx pt a) (WhenSome (modes cx.sc cx.inv)) := by
  cases a <;> rw [atomTy] <;> rw [AtomSource] at source
  all_goals repeat' first
    | with_reducible refine returnsBind (place decls source locals) (fun pl good => ?_)
    | with_reducible refine returnsBind (suffix source) (fun ty good => ?_)
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact True.intro
    | exact ArgumentType.unit
    | assumption
    | (apply ArgumentType.run.mp; assumption)
    | dsimp only [WhenSome, modes, Mode] at *
    | split

/-! ## TYPE-9 -/

theorem placements (decides : PlacementDecides) (decls : Declarations inv) {sc : NameScope} {cx : TCtx}
    (values : ∀ u, ValueType cx u → ArgumentType inv ctx nc u)
    (fields : ∀ f ∈ sc.d.fields, ArgumentType inv ctx nc (elabTy! sc none f.ty))
    (clear : ∀ q s, (q, s) ∈ type9Questions sc cx → (judgeType9 inv [q]).toRejection s = none) :
    ∀ q s, (q, s) ∈ type9Questions sc cx → ∀ u, q.placed = .value u →
      ArgumentType inv ctx nc u ∧ PlacementHolds inv u q.site := by
  intro q s mem u eq
  have ok := clear q s mem
  have valid : ArgumentType inv ctx nc u := by
    simp only [type9Questions, List.mem_append, List.mem_flatMap] at mem
    rcases mem with ⟨f, hf, ask⟩ | ⟨⟨v, site⟩, hv, ask⟩
    · have h := fields f hf
      generalize elabTy! sc none f.ty = v at ask h
      split at ask
      · contradiction
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ask)
        cases eq
        exact h
    · have h := values v (.inl ⟨site, hv⟩)
      split at ask
      · contradiction
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ask)
        cases eq
        exact h
  refine ⟨valid, ((decides inv decls).2 u q.site valid.1).mp ?_⟩
  cases e : (placeSumAt inv u q.site).refused with
  | none => simp [decidePlacement, e]
  | some v =>
    obtain ⟨x, site⟩ := v
    simp [judgeType9, firstReject, eq, e, Verdict.toRejection] at ok

end Scope
end Kernel.L3
