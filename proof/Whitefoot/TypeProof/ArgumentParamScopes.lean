import Whitefoot.TypeProof.ApplicationDirect
import Whitefoot.TypeProof.ArgumentKinds

/-! # Parameters in the arguments a declaration writes

An expansion read in the writer's scope names only the writer's
parameters: a type or const parameter its lookup finds among the
writer's locals, a function parameter among its expanded function
binders, and a group's forwarded binders. A binding's scope supplies
none, since its header is empty. A member read in its interface is
renamed into the receiver, whose introduction gives one binder for
each of the interface's parameters. A direct call compares its
arguments with the callee's direct header. -/

namespace Kernel.L3

open ApplicationReports
open Modules (Site TyW)

/-! ## Positions of a header -/

theorem count_index : ∀ (ks : List Kind) (k : Kind) (j : Nat), j < ks.count k →
    ∃ i, ks[i]? = some k ∧ (ks.take i).count k = j
  | [], _, _, h => by simp at h
  | x :: ks, k, j, h => by
    by_cases hx : x = k
    · subst hx
      cases j with
      | zero => exact ⟨0, rfl, by simp⟩
      | succ j =>
        rw [List.count_cons_self] at h
        obtain ⟨i, hi, hc⟩ := count_index ks x j (by omega)
        exact ⟨i + 1, by simpa using hi, by rw [List.take_succ_cons, List.count_cons_self, hc]⟩
    · have skip : (x :: ks).count k = ks.count k := by simp [hx]
      rw [skip] at h
      obtain ⟨i, hi, hc⟩ := count_index ks k j h
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rw [List.take_succ_cons]
      simp [hx, hc]

theorem ordinal_of_lt {ks : List Kind} {k : Kind} {j : Nat} (h : j < ks.count k) :
    (ordinal? ks k j).isSome = true := by
  obtain ⟨i, hi, hc⟩ := count_index ks k j h
  have num := numbering ks
  have pos := num.2.1 i k hi
  rw [hc] at pos
  rw [(num.2.2.1 i k j).mpr pos]
  rfl

theorem types_count (sc : NameScope) : (header sc).count .ty = (boundsOf sc sc.d).length :=
  PartTypes.header_types sc

theorem fn_count (sc : NameScope) : (header sc).count .fn = (fnBinders sc).length := by
  rw [header_eq, fnBinders_eq]
  generalize expandParams sc sc.d.header.generics = ps
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, kindOf, List.count_cons, List.filterMap_cons,
      List.length_cons, ih] <;> rfl

/-! ## Const parameters -/

theorem const_zero {n : Nat} : ∀ c : CArg, constInScope 0 c = true → constInScope n c = true
  | .param j, h => by simp [constInScope] at h
  | .op _ a b, h => by
    simp only [constInScope, Bool.and_eq_true] at h ⊢
    exact ⟨const_zero a h.1, const_zero b h.2⟩
  | .lit _, _ => rfl
  | .named _, _ => rfl

/-- A parameter the empty header admits is admitted by every header. -/
theorem param_empty {ks : List Kind} : ∀ {b : Argument}, paramIn [] b = true → paramIn ks b = true
  | .typeParam j, h => by simp [paramIn, ordinal?, positions] at h
  | .fnParam j, h => by simp [paramIn, ordinal?, positions] at h
  | .constant c, h => by
    show constInScope (ks.count Kind.const) c = true
    exact const_zero c h
  | .int .., _ => rfl
  | .float _, _ => rfl
  | .unit, _ => rfl
  | .nominal .., _ => rfl
  | .function .., _ => rfl

theorem const_sub {a b : Argument} (h : Subterm a b) :
    ∀ c, a = .constant c → ∀ n, constInScope n c = true →
      ∃ c', b = .constant c' ∧ constInScope n c' = true := by
  induction h with
  | self a => intro c eq n ok; exact ⟨c, eq, ok⟩
  | nominal => intro c eq; cases eq
  | function => intro c eq; cases eq
  | left o x y a _ ih =>
    intro c eq n ok
    cases eq
    simp only [constInScope, Bool.and_eq_true] at ok
    exact ih x rfl n ok.1
  | right o x y a _ ih =>
    intro c eq n ok
    cases eq
    simp only [constInScope, Bool.and_eq_true] at ok
    exact ih y rfl n ok.2

theorem const_param {ks : List Kind} {c : CArg} {b : Argument}
    (ok : constInScope (ks.count .const) c = true) (sub : Subterm (.constant c) b) :
    paramIn ks b = true := by
  obtain ⟨c', rfl, good⟩ := const_sub sub c rfl _ ok
  exact good

theorem elabCTerm_scoped {sc : NameScope} (ls : sc.locals = localsOf sc.d) {pt : Point}
    {site : Site} {t : Modules.CTerm} {a : CArg} (h : elabCTerm sc pt site t = .ok a) :
    constInScope ((header sc).count .const) a = true := by
  cases t with
  | num v => cases h; rfl
  | name n =>
    rw [elabCTerm] at h
    split at h
    · cases h
    · rename_i l get
      cases h
      obtain ⟨k, hk, _, cls, _, binder, other, _⟩ :=
        Scope.localName lookupUnique ls (by intro h; cases h) get
      change some n = some k at hk
      cases hk
      change l.cls ∈ [DeclClass.namedConst, .constGeneric] at cls
      have mem := binder (List.mem_singleton.mp ((List.mem_cons.mp cls).resolve_left other))
      simp only [constInScope, decide_eq_true_eq]
      rw [Scope.nconst]
      exact Scope.indexBound mem
    · cases h
      split
      · split <;> rfl
      · rfl
    · cases h
      rfl

theorem elabConst_scoped {sc : NameScope} (ls : sc.locals = localsOf sc.d) {pt : Point}
    {site : Site} {c : Modules.ConstW} {a : CArg} (h : elabConst sc pt site c = .ok a) :
    constInScope ((header sc).count .const) a = true := by
  unfold elabConst at h
  cases hl : elabCTerm sc pt site c.left with
  | error e => rw [hl] at h; cases h
  | ok x =>
    rw [hl] at h
    cases hop : c.op with
    | none =>
      rw [hop] at h
      cases h
      exact elabCTerm_scoped ls hl
    | some op =>
      obtain ⟨o, mode, r⟩ := op
      rw [hop] at h
      cases hr : elabCTerm sc pt site r with
      | error e => simp only [hr] at h; cases h
      | ok y =>
        simp only [hr] at h
        cases h
        simp only [constInScope, Bool.and_eq_true]
        exact ⟨elabCTerm_scoped ls hl, elabCTerm_scoped ls hr⟩

/-! ## Type and function parameters -/

/-- A type reads as a parameter only through its head name's local. -/
theorem shapeTy_param {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {j : Nat}
    (read : shapeTy sc pt s w = .ok (.param j)) :
    ∃ q k rest l, w = .name q k :: rest ∧ lookup sc (typeNameUse q pt s) = .ok (.local l) ∧
      j = typeParamIndex sc.d l.name := by
  cases w with
  | nil =>
    have h := Scope.oneType read
    simp [shapeArgs, shapeItems] at h
    cases h
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨found, args, get, eq⟩ := shapeTy_name read
      cases found with
      | «local» l =>
        have same : Ty.param j = Ty.param (typeParamIndex sc.d l.name) := eq
        injection same with same
        exact ⟨q, k, rest, l, rfl, get, same⟩
      | target dst cls =>
        exfalso
        unfold namedTy at eq
        split at eq <;> simp_all
    | const c =>
      have h := Scope.oneType read
      simp only [shapeArgs, List.length_cons, shapeItems] at h
      split at h <;> cases h
    | fnArg q k =>
      have h := Scope.oneType read
      simp only [shapeArgs, List.length_cons, shapeItems] at h
      split at h <;> cases h
    | run =>
      obtain ⟨u, eq, _⟩ := Scope.contiguous read
      cases eq
    | prim kw =>
      exfalso
      have h := Scope.oneType read
      cases hp : primTy kw with
      | none =>
        simp [shapeArgs, shapeItems, hp] at h
        cases h
      | some t =>
        simp [shapeArgs, shapeItems, hp] at h
        unfold primTy at hp
        obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp hp
        split at hx <;> cases hx <;> cases h

theorem formal_lt {sc : NameScope} {q : Modules.Path} {pt : Point} {s : Site}
    {qualifier : List TyW} {k : Nat} (h : fnArgTarget sc q pt s qualifier = .ok (.formal k)) :
    k < (fnBinders sc).length := by
  unfold fnArgTarget ordinaryFnArgTarget at h
  dsimp only at h
  repeat' split at h
  all_goals (cases h; try exact ArgumentExpansion.index_lt (by assumption))

/-- A group's forwarded binders are parameters of the introducing header. -/
theorem forwards_param {sc : NameScope} {gi : Nat} {g : Modules.Generic}
    (gen : g ∈ sc.d.header.generics) (group : g.kind = "interface") :
    ∀ x ∈ forwards sc gi g, ∀ b, Subterm x b → paramIn (header sc) b = true := by
  intro x hx b sub
  unfold forwards at hx
  rcases List.mem_append.mp hx with hb | hf
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
    cases ty : Modules.isTypeId n
    · simp [ty] at sub
      cases sub
      show constInScope ((header sc).count .const) (.param (constParamIndex sc.d n)) = true
      simp only [constInScope, decide_eq_true_eq]
      rw [Scope.nconst]
      apply Scope.indexBound
      exact List.mem_flatMap.mpr ⟨g, gen, by simp [group, hn, ty]⟩
    · simp [ty] at sub
      cases sub
      apply ordinal_of_lt
      rw [types_count]
      exact Scope.typeIndex (List.mem_flatMap.mpr ⟨g, gen, by simp [group, hn, ty]⟩)
  · obtain ⟨⟨j, n⟩, hj, e⟩ := List.mem_filterMap.mp hf
    dsimp only at e
    split at e <;> cases e
    cases sub
    apply ordinal_of_lt
    rw [fn_count]
    exact List.mem_range.mp (List.of_mem_zip hj).1

theorem scope_locals {sc src : NameScope} {r : Modules.DeclRef} {d : Modules.DeclView}
    (h : scopeOf sc r d = some src) : ∃ m f, src = NameScope.of sc.pr sc.l3 sc.p m f d := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, f, rfl⟩

theorem group_of {sc src : NameScope} {g : Modules.Generic} {r : Modules.DeclRef}
    (h : groupScope sc g = some (r, src)) : ∃ m f d, src = NameScope.of sc.pr sc.l3 sc.p m f d := by
  unfold groupScope at h
  split at h
  · split at h
    · split at h
      · obtain ⟨dst, scope, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨m, f, rfl⟩ := scope_locals scope
        exact ⟨m, f, _, rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-! ## Expansions -/

/-- Every parameter of an expansion read in a scope is one of that
scope's own parameters. -/
theorem expansion_params {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument} (h : Expands sc pt s ws xs) :
    sc.locals = localsOf sc.d → BindingHeadersEmpty sc.p →
      ∀ x ∈ xs, ∀ b, Subterm x b → paramIn (header sc) b = true := by
  induction h with
  | nil => intro _ _ x hx; cases hx
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro ls headers a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih ls headers a h
    · exact iy ls headers a h
  | const sc pt s c a ok =>
    intro ls _ x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    exact const_param (elabConst_scoped ls ok) sub
  | atom sc pt s w t a _ read named part =>
    intro ls _ x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    cases a with
    | typeParam j =>
      cases sub
      have eq : t = .param j := (Option.some.inj part).symm
      subst eq
      obtain ⟨q, k, rest, l, _, get, rfl⟩ := shapeTy_param read
      obtain ⟨n, _, name, cls, binder, _, _, other⟩ :=
        Scope.localName lookupUnique ls (by intro h; cases h) get
      change l.cls ∈ [DeclClass.genericType, .nominalType] at cls
      have mem := binder ((List.mem_cons.mp cls).resolve_right
        fun e => other (List.mem_singleton.mp e))
      apply ordinal_of_lt
      rw [types_count]
      exact Scope.typeIndex (sc := sc) (name.symm ▸ mem)
    | nominal d ys => exact (named d _ _ _ (Option.some.inj part).symm).elim
    | fnParam => cases part
    | constant => cases part
    | function => cases part
    | int => cases sub; rfl
    | float => cases sub; rfl
    | unit => cases sub; rfl
  | nominal sc pt s q n rest items d ts cs fs args _ _ _ _ ih =>
    intro ls headers x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    cases sub with
    | self => rfl
    | nominal _ _ z _ hz inner => exact ih ls headers z hz y inner
  | formal sc pt s q a rest qualifier j _ target =>
    intro _ _ x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    cases sub
    apply ordinal_of_lt
    rw [fn_count]
    exact formal_lt target
  | function sc pt s q n rest items target r args _ _ _ _ _ ih =>
    intro ls headers x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    cases sub with
    | self => rfl
    | function _ _ z _ hz inner => exact ih ls headers z hz y inner
  | boundMember sc pt s q r b j src args selected _ _ _ hp _ ih =>
    intro ls headers x hx y sub
    rw [List.mem_singleton.mp hx] at sub
    exact ih ls headers selected (List.mem_of_getElem? hp) y sub
  | binding sc pt s q r b bsc target items dst args entries group scope _ _ _ _ _ _ ia ie =>
    intro ls headers x hx y sub
    have gens := BindingHeadersEmpty.target headers group scope
    obtain ⟨m, f, rfl⟩ := scope_locals scope
    have empty : header (NameScope.of sc.pr sc.l3 sc.p m f b) = [] := by
      unfold header
      rw [gens]
      rfl
    have inner : paramIn [] y = true := by
      rw [← empty]
      rcases List.mem_append.mp hx with h | h
      · exact ia rfl headers x h y sub
      · exact ie rfl headers x h y sub
    exact param_empty inner
  | group sc pt s q n rest items r d gi g _ _ found =>
    intro _ _ x hx y sub
    obtain ⟨gen, kind⟩ := Scope.fromIntro (List.mem_of_find?_eq_some found)
    exact forwards_param gen kind x hx y sub

theorem expandParams_of {sc : NameScope} (v : InRecord sc) : ExpandParams sc := by
  intro headers pt s ws xs h
  exact expansion_params h (congrArg NameScope.locals v.original) headers

/-! ## Members renamed into the receiver -/

theorem subst_scoped {n n' : Nat} {ρ : List CArg} (bound : n' ≤ ρ.length)
    (actuals : ∀ d ∈ ρ, constInScope n d = true) :
    ∀ c : CArg, constInScope n' c = true → constInScope n (c.subst ρ) = true
  | .lit _, _ => rfl
  | .named _, _ => rfl
  | .param k, h => by
    simp only [constInScope, decide_eq_true_eq] at h
    simp only [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < ρ.length),
      Option.getD_some]
    exact actuals _ (List.getElem_mem _)
  | .op o a b, h => by
    simp only [constInScope, Bool.and_eq_true] at h
    have ha := subst_scoped bound actuals a h.1
    have hb := subst_scoped bound actuals b h.2
    rw [CArg.subst]
    generalize CArg.subst ρ a = a' at ha ⊢
    generalize CArg.subst ρ b = b' at hb ⊢
    split
    · split <;> rfl
    · simp only [constInScope, Bool.and_eq_true]
      exact ⟨ha, hb⟩

mutual
theorem subst_param {ks ks' : List Kind} {xs : List Argument}
    (actuals : ∀ x ∈ xs, ∀ y, Subterm x y → paramIn ks y = true)
    (consts : ks'.count .const ≤ (constants xs).length) :
    ∀ (b a : Argument), (∀ y, Subterm b y → paramIn ks' y = true) → substitute xs b = some a →
      ∀ y, Subterm a y → paramIn ks y = true
  | .typeParam j, a, _, h => by
    have get : (xs.filter fun x => x.kind == .ty)[j]? = some a := h
    exact actuals a (List.mem_filter.mp (List.mem_of_getElem? get)).1
  | .fnParam j, a, _, h => by
    have get : (xs.filter fun x => x.kind == .fn)[j]? = some a := h
    exact actuals a (List.mem_filter.mp (List.mem_of_getElem? get)).1
  | .constant c, a, ok, h => by
    cases h
    intro y sub
    have own : constInScope (ks'.count .const) c = true := ok _ (.self _)
    apply const_param _ sub
    exact subst_scoped consts (fun d hd => actuals _ (GeneratedProof.constant_mem hd) _ (.self _)) c own
  | .nominal d ys, a, ok, h => by
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    intro y sub
    cases sub with
    | self => rfl
    | nominal _ _ z _ hz' inner =>
      exact substList_param actuals consts ys zs
        (fun w hw y s => ok y (.nominal _ _ _ _ hw s)) hz z hz' y inner
  | .function r ys, a, ok, h => by
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    intro y sub
    cases sub with
    | self => rfl
    | function _ _ z _ hz' inner =>
      exact substList_param actuals consts ys zs
        (fun w hw y s => ok y (.function _ _ _ _ hw s)) hz z hz' y inner
  | .int .., a, _, h => by cases h; intro y sub; cases sub; rfl
  | .float _, a, _, h => by cases h; intro y sub; cases sub; rfl
  | .unit, a, _, h => by cases h; intro y sub; cases sub; rfl

theorem substList_param {ks ks' : List Kind} {xs : List Argument}
    (actuals : ∀ x ∈ xs, ∀ y, Subterm x y → paramIn ks y = true)
    (consts : ks'.count .const ≤ (constants xs).length) :
    ∀ (ys zs : List Argument), (∀ w ∈ ys, ∀ y, Subterm w y → paramIn ks' y = true) →
      substituteList xs ys = some zs → ∀ z ∈ zs, ∀ y, Subterm z y → paramIn ks y = true
  | [], zs, _, h => by
    cases h
    intro z hz
    cases hz
  | w :: ws, zs, ok, h => by
    cases hw : substitute xs w with
    | none => simp [substituteList, hw] at h
    | some b =>
      cases hws : substituteList xs ws with
      | none => simp [substituteList, hw, hws] at h
      | some zs' =>
        simp [substituteList, hw, hws] at h
        subst h
        intro z hz y sub
        rcases List.mem_cons.mp hz with rfl | hz
        · exact subst_param actuals consts w z (fun y s => ok w List.mem_cons_self y s) hw y sub
        · exact substList_param actuals consts ws zs'
            (fun v hv y s => ok v (List.mem_cons_of_mem _ hv) y s) hws z hz y sub
end

theorem constants_append (xs ys : List Argument) :
    constants (xs ++ ys) = constants xs ++ constants ys := by
  unfold constants
  exact List.filterMap_append

theorem constants_fns {ys : List Argument} (h : ∀ y ∈ ys, y.kind = .fn) : constants ys = [] := by
  unfold constants
  apply List.filterMap_eq_nil_iff.mpr
  intro y hy
  have k := h y hy
  cases y <;> first | rfl | cases k

theorem forwards_constants (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    (constants (forwards sc gi g)).length = (g.binders.filter (!Modules.isTypeId ·)).length := by
  unfold forwards
  rw [constants_append, constants_fns (ys := List.filterMap _ _), List.append_nil]
  · generalize g.binders = bs
    induction bs with
    | nil => rfl
    | cons b bs ih => cases h : Modules.isTypeId b <;> simp_all [constants]
  · intro y hy
    obtain ⟨⟨j, n⟩, _, e⟩ := List.mem_filterMap.mp hy
    dsimp only at e
    split at e <;> cases e
    rfl

/-- The program's argument checks hold at the declaration and in the
interface it introduces, so the introduction has one const binder for
each const parameter of the interface. -/
theorem member_consts {sc isc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (records : CompleteRecords sc.p) {g : Modules.Generic} {r : Modules.DeclRef}
    (gen : g ∈ sc.d.header.generics) (group : groupScope sc g = some (r, isc)) :
    Scope.ncOf isc = (g.binders.filter (!Modules.isTypeId ·)).length := by
  have origin : Scope.RecordAt sc sc := by
    obtain ⟨hm, hd⟩ := v.moduleDecl
    exact ⟨sc.m, hm, sc.f, sc.d, hd, v.original⟩
  have src := Scope.groupRecord origin gen group
  obtain ⟨_, _, _, iface⟩ := Scope.groupDecl group
  have legal := src.genericKinds records iface
  obtain ⟨vi, _⟩ := v.member gen group
  obtain ⟨m, f, d, rfl⟩ := group_of group
  have mine := (Scope.argumentChecks (clean_of v pass)).1
  have theirs := (Scope.argumentChecks (clean_of vi pass)).1
  obtain ⟨params, len, kinds⟩ := Scope.groupInputs mine gen group legal theirs
  exact (Scope.binderLengths params len kinds).2

/-- A use names only the writer's parameters. -/
theorem useParams_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    UseParams sc := by
  have ls : sc.locals = localsOf sc.d := congrArg NameScope.locals v.original
  intro s a used bound y sub
  rcases used with call | member | ⟨pt, w, _, xs, ex, hx⟩ | ⟨id, xs, hc, rfl⟩
  · obtain ⟨i, c, _, _, target⟩ := call
    simp only [TargetOf] at target
    split at target
    · obtain ⟨k, hk, rfl⟩ := target
      cases sub
      apply ordinal_of_lt
      rw [fn_count]
      exact (List.getElem?_eq_some_iff.mp hk).1
    · obtain ⟨_, _, _, _, _, _, _, _, hk, rfl⟩ := target
      cases sub
      apply ordinal_of_lt
      rw [fn_count]
      exact (List.getElem?_eq_some_iff.mp hk).1
    · obtain ⟨args, ex, rfl⟩ := target
      cases sub with
      | self => rfl
      | function _ _ z _ hz inner => exact expansion_params ex ls bound.headers z hz y inner
    · obtain ⟨_, args, ex, rfl⟩ := target
      cases sub with
      | self => rfl
      | function _ _ z _ hz inner => exact expansion_params ex ls bound.headers z hz y inner
    · exact target.elim
  · obtain ⟨site, gi, g, hg, r, isc, group, mem, hmem, w, b, hw, item, hs⟩ := member
    have kind := bound.member site gi g r isc hg group mem hmem w hw b item hs
    have gen : g ∈ sc.d.header.generics := List.mem_of_getElem? hg
    have count := member_consts v pass bound.records gen group
    obtain ⟨xs, ex, hb⟩ := item
    obtain ⟨m, f, d, rfl⟩ := group_of group
    have own := expansion_params ex rfl bound.headers b hb
    apply subst_param (ks' := header (NameScope.of sc.pr sc.l3 sc.p m f d))
      (forwards_param gen kind) _ b a own hs y sub
    rw [Scope.nconst, count, forwards_constants]
    exact Nat.le_refl _
  · exact expansion_params ex ls bound.headers a hx y sub
  · obtain ⟨_, _, _, _, _, ex⟩ := hc
    cases sub with
    | self => rfl
    | nominal _ _ z _ hz inner => exact expansion_params ex ls bound.headers z hz y inner

/-! ## Direct calls -/

theorem directKinds_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (direct : DirectChecks sc (argumentFaults sc)) : DirectKinds sc := by
  have clean := clean_of v pass
  obtain ⟨u, unit⟩ := v.selected
  intro s r xs ks call expected
  apply Classical.byContradiction
  intro wrong
  obtain ⟨i, c, written, _, target⟩ := call
  obtain ⟨_, extra, mismatch⟩ := direct i c written
  rw [clean] at extra mismatch
  have kept := target
  simp only [TargetOf] at target
  split at target
  · obtain ⟨_, _, h⟩ := target
    cases h
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := target
    cases h
  next m f d found =>
    obtain ⟨args, read, eq⟩ := target
    cases eq
    by_cases empty : d.header.generics = []
    · have hdr := directSourceHeader (cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) unit
        (Selection.written_callee written) found
      have hk := Option.some.inj (hdr.symm.trans expected)
      subst hk
      have none : c.targs = [] := by
        apply Classical.byContradiction
        intro more
        exact List.not_mem_nil (extra (by simp only [found, empty]) more)
      rw [none] at read
      cases read
      apply wrong
      rw [header_eq]
      show [] = (expandParams _ d.header.generics).map kindOf
      rw [empty]
      rfl
    · exact not_cites (mismatch _ _ _ kept expected wrong (by simp only [found]; simpa using empty))
  next name found =>
    obtain ⟨_, args, read, eq⟩ := target
    cases eq
    cases implicit : Prelude.implicitHeader name with
    | true =>
      obtain ⟨f, record, generic⟩ := ApplicationReports.implicitFunction implicit
      have spec : sc.l3.prelSig name = some f.header := by
        show (Prelude.function? name).map (·.header) = some f.header
        rw [record]
        rfl
      have bad := mismatch _ _ _ kept expected wrong (by
        simp only [found, spec, Option.map_some]
        split
        · simp
        · simpa using generic)
      simp only [implicit, ↓reduceIte] at bad
      obtain ⟨_, mem, _⟩ := bad
      exact List.not_mem_nil mem
    | false =>
      have exchange : sc.l3.exchange name = false := by
        cases e : sc.l3.exchange name with
        | false => rfl
        | true =>
          have h := ApplicationReports.implicit_of_exchange e
          rw [implicit] at h
          contradiction
      by_cases open_ : (sc.l3.prelSig name).map (·.generics) = some []
      · obtain ⟨sig, spec, gen⟩ := Option.map_eq_some_iff.mp open_
        have hk : ks = [] := by
          simp only [directHeader, functionHeader, implicit, Bool.false_eq_true, ↓reduceIte, spec,
            Option.map_some, Option.some.injEq] at expected
          rw [← expected, gen]
          rfl
        have none : c.targs = [] := by
          apply Classical.byContradiction
          intro more
          exact List.not_mem_nil (extra (by simp only [found, exchange, Bool.false_eq_true,
            ↓reduceIte, open_]) more)
        rw [none] at read
        cases read
        exact wrong hk.symm
      · have bad := mismatch _ _ _ kept expected wrong
          (by simp only [found, exchange, Bool.false_eq_true, ↓reduceIte]; exact open_)
        simp only [implicit, Bool.false_eq_true, ↓reduceIte] at bad
        exact not_cites bad
  · exact target.elim

end Kernel.L3

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.L3
export Kernel.L3.GeneratedProof (constant_mem)
end Kernel.L3

theorem Kernel.L3.findIdx_lt :
    type_of% @Kernel.L3.ArgumentExpansion.index_lt := @Kernel.L3.ArgumentExpansion.index_lt
