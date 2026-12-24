import Whitefoot.TypeProof.BoundaryGroups
import Whitefoot.TypeProof.BoundarySlots
import Whitefoot.TypeProof.ElaboratedShapes
import Whitefoot.TypeProof.RootValues

/-! # The const checks and types of an interface declaration (#1658)

Under MOD-15 a defined function's interface declaration asks no failed const
question where its definition asks none (`boundaryConstsQuiet`), and at each
position the two have a const parameter of one integer type or neither has a
const parameter of an integer type (`boundaryConstTypes`). An integer type is
one primitive token, which reads alike in every scope. No other type is
compared here, since a supplied argument admits only an integer type
[CONST-1]. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program Generic TyW)

/-! ## Integer types -/

/-- Two types that are one integer type where either is an integer type. -/
def SameInteger (t u : Ty) : Prop := ∀ v : Ty, v.intRange?.isSome = true → (t = v ↔ u = v)

theorem SameInteger.refl (t : Ty) : SameInteger t t := fun _ _ => Iff.rfl

/-- A written type elaborates to an integer type only as its keyword. -/
theorem prim_of_int {sc : NameScope} {w : TyW} {b : Nat} {signed : Bool}
    (h : elabTy! sc none w = .int b signed) : ∃ kw, w = [.prim kw] ∧ primTy kw = some (.int b signed) := by
  have full : elabTy sc none default w = .ok (.int b signed) := by
    unfold elabTy! at h
    split at h
    · rename_i e
      rw [e, h]
    · cases h
  have read : shapeTy sc none default w = .ok (.int b signed) := by
    simpa only [strip] using elab_strip full
  cases w with
  | nil =>
    have one := Scope.oneType read
    simp [shapeArgs, shapeItems] at one
    cases one
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨found, args, _, eq⟩ := shapeTy_name read
      unfold namedTy at eq
      split at eq <;> cases eq
    | const c =>
      have one := Scope.oneType read
      simp only [shapeArgs, List.length_cons, shapeItems] at one
      split at one <;> cases one
    | fnArg q k a =>
      have one := Scope.oneType read
      simp only [shapeArgs, List.length_cons, shapeItems] at one
      split at one <;> cases one
    | run =>
      obtain ⟨_, eq, _⟩ := Scope.contiguous read
      cases eq
    | prim kw =>
      have one := Scope.oneType read
      cases hp : primTy kw with
      | none =>
        simp [shapeArgs, shapeItems, hp] at one
        cases one
      | some t =>
        have step : shapeArgs sc none default false 1 (.prim kw :: rest) = .ok ([.ty t], rest) := by
          simp only [shapeArgs, List.length_cons, shapeItems, hp] <;> rfl
        have same := step.symm.trans one
        cases same
        exact ⟨kw, rfl, hp⟩

theorem elab_prim {sc : NameScope} {kw : String} {b : Nat} {signed : Bool}
    (h : primTy kw = some (.int b signed)) : elabTy! sc none [.prim kw] = .int b signed := by
  have shape : shapeTy sc none default [.prim kw] = .ok (.int b signed) := by
    simp only [shapeTy, shapeArgs, List.length_cons, List.length_nil, shapeItems, h] <;> rfl
  have full : elabTy sc none default [.prim kw] = .ok (.int b signed) :=
    (elab_atom (by intros; simp) (by intros; simp)).mpr shape
  simp only [elabTy!, full]

section Types

variable {res₁ res₂ : Modules.Path → String} {g₁ g₂ : List String} {sc₁ sc₂ : NameScope} {w₁ w₂ : TyW}

private theorem integer_forward (rel : Pointwise (TokRel res₁ g₁ res₂ g₂) w₁ w₂) {v : Ty}
    (int : v.intRange?.isSome = true) (h : elabTy! sc₁ none w₁ = v) : elabTy! sc₂ none w₂ = v := by
  cases v with
  | int b signed =>
    obtain ⟨kw, rfl, prim⟩ := prim_of_int h
    cases rel with
    | cons head tail =>
      cases head
      cases tail
      exact elab_prim prim
  | _ => simp [Ty.intRange?] at int

/-- Two written types related token by token are one integer type in their
scopes, or neither is an integer type. -/
theorem sameInteger_of_tokens (rel : Pointwise (TokRel res₁ g₁ res₂ g₂) w₁ w₂) :
    SameInteger (elabTy! sc₁ none w₁) (elabTy! sc₂ none w₂) := fun _ int =>
  ⟨integer_forward rel int,
    integer_forward ((pointwise_flip rel).imp_mem fun _ _ _ _ r => r.symm) int⟩

end Types

/-! ## Expanded parameters -/

/-- Two expanded parameters of one kind, const parameters with types that
agree where one is an integer type. The names may differ. -/
inductive ParamRel : XParam → XParam → Prop
  | ty {a b : String} {x y : Bound} : ParamRel (.ty a x) (.ty b y)
  | c {a b : String} {t u : Ty} : SameInteger t u → ParamRel (.c a t) (.c b u)
  | fn {a b : String} {x y : Option Modules.FnSigW} : ParamRel (.fn a x) (.fn b y)

theorem ParamRel.refl : ∀ x, ParamRel x x
  | .ty .. => .ty
  | .c _ t => .c (.refl t)
  | .fn .. => .fn

theorem ParamRel.symm {x y : XParam} (h : ParamRel x y) : ParamRel y x := by
  cases h with
  | ty => exact .ty
  | c s => exact .c fun v int => (s v int).symm
  | fn => exact .fn

private theorem receiver_forward {ps qs : List XParam} (rel : Pointwise ParamRel ps qs) {j : Nat} {v : Ty}
    (int : v.intRange?.isSome = true) (h : slotReceiver ps j = some v) : slotReceiver qs j = some v := by
  unfold slotReceiver at h ⊢
  cases at_ : ps[j]? with
  | none =>
    rw [at_] at h
    cases h
  | some x =>
    rw [at_] at h
    obtain ⟨y, hy, r⟩ := rel.getElem? at_
    rw [hy]
    cases r with
    | ty => cases h
    | fn => cases h
    | c s =>
      cases h
      exact congrArg some ((s _ int).mp rfl)

theorem receivers_same {ps qs : List XParam} (rel : Pointwise ParamRel ps qs) (j : Nat) {v : Ty}
    (int : v.intRange?.isSome = true) : slotReceiver ps j = some v ↔ slotReceiver qs j = some v :=
  ⟨receiver_forward rel int,
    receiver_forward ((pointwise_flip rel).imp_mem fun _ _ _ _ r => r.symm) int⟩

/-- One position of a generic list as `expandParams` reads it. -/
private def readHead : ParamHead → XParam
  | .ty n b => .ty n b
  | .c n (some (src, w)) => .c n (elabTy! src none w)
  | .c n none => .c n Ty.u64
  | .fn n s => .fn n s

private def HeadRel (x y : ParamHead) : Prop := ParamRel (readHead x) (readHead y)

private theorem HeadRel.refl (x : ParamHead) : HeadRel x x := ParamRel.refl _

private theorem binders_rel {f g : Nat × String → ParamHead} {bs cs : List String}
    (pattern : bs.map Modules.isTypeId = cs.map Modules.isTypeId)
    (each : ∀ i b c, Modules.isTypeId b = Modules.isTypeId c → HeadRel (f (i, b)) (g (i, c))) :
    Pointwise HeadRel ((Modules.indexed bs).map f) ((Modules.indexed cs).map g) := by
  refine (indexed_rel (Pointwise.of_map pattern)).map fun x y h => ?_
  obtain ⟨i, b⟩ := x
  obtain ⟨j, c⟩ := y
  obtain ⟨e, same⟩ := h
  dsimp only at e same
  subst e
  exact each i b c same

/-- The two generic lists of an interface pair expand to related parameters. -/
theorem InterfacePair.params {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d dI : DeclView}
    (pair : InterfacePair pr l3 sel p u m f d dI) :
    Pointwise ParamRel (expandParams (NameScope.of pr l3 p m m.interfaceFile dI) dI.header.generics)
      (expandParams (NameScope.of pr l3 p m f d) d.header.generics) := by
  unfold expandParams
  refine Pointwise.map (R := HeadRel) ?_ fun a b h => by
    rcases a with _ | ⟨_, _ | _⟩ | _ <;> rcases b with _ | ⟨_, _ | _⟩ | _ <;> exact h
  unfold paramHeads
  refine pair.agree.indexed.flatMap fun x y h => ?_
  obtain ⟨k, g₁⟩ := x
  obtain ⟨k', g₂⟩ := y
  obtain ⟨e, h₁, h₂⟩ := h
  dsimp only at e h₁ h₂ ⊢
  subst e
  obtain ⟨kind, group⟩ := pair.agree.position k g₁ g₂ h₁ h₂
  have form₁ := ModuleInput.generics_valid pair.declaredSide.shape _ (List.mem_of_getElem? h₁)
  have form₂ := ModuleInput.generics_valid pair.definedSide.shape _ (List.mem_of_getElem? h₂)
  rcases generic_token form₁ with ⟨k₁, _⟩ | ⟨k₁, _⟩ | ⟨k₁, _⟩ | ⟨k₁, _⟩
  · have k₂ : g₂.kind = "" := kind.symm.trans k₁
    simp only [k₁, k₂, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact .cons ParamRel.ty .nil
  · have k₂ : g₂.kind = "const" := kind.symm.trans k₁
    simp only [k₁, k₂, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have normal : normalGeneric (Modules.identity pr p m m.interfaceFile) dI.header g₁ =
        normalGeneric (Modules.identity pr p m f) d.header g₂ := by
      have same := congrArg (fun s => s.generics[k]?) pair.headers
      simp only [normalize_generics, List.getElem?_map, h₁, h₂, Option.map_some, Option.some.injEq] at same
      exact same
    have stream := congrArg Modules.NGeneric.bounds normal
    rw [const_bounds form₁ k₁, const_bounds form₂ k₂] at stream
    have rel := (rootRel_of_stream (typeTokens_tokens (const_param_parts form₁ k₁).2.2.2)
      (typeTokens_tokens (const_param_parts form₂ k₂).2.2.2) stream default default).related
    exact .cons (ParamRel.c (sameInteger_of_tokens rel)) .nil
  · have k₂ : g₂.kind = "fn" := kind.symm.trans k₁
    simp only [k₁, k₂, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact .cons ParamRel.fn .nil
  · have k₂ : g₂.kind = "interface" := kind.symm.trans k₁
    obtain ⟨scope, pattern⟩ := group k₁
    simp only [k₁, k₂, String.reduceBEq, ↓reduceIte]
    rw [scope]
    cases groupScope (NameScope.of pr l3 p m f d) g₂ with
    | none =>
      refine (Pointwise.of_map pattern).map fun b c same => ?_
      rw [same]
      split
      · exact ParamRel.ty
      · exact ParamRel.c (.refl _)
    | some x =>
      obtain ⟨_, isc⟩ := x
      refine Pointwise.append (binders_rel pattern fun j b c same => ?_) (pointwise_refl HeadRel.refl _)
      dsimp only
      rw [same]
      cases isc.d.header.generics[j]? with
      | none =>
        dsimp only
        split
        · exact ParamRel.ty
        · exact ParamRel.c (.refl _)
      | some h =>
        dsimp only
        split
        · exact ParamRel.ty
        · split <;> exact ParamRel.c (.refl _)

end L3

/-! ## The two statements -/

/-- Under MOD-15 a defined function's interface declaration asks no failed
const question at a literal vector at which its definition asks none. -/
theorem boundaryConstsQuiet : BoundaryConstsQuiet :=
  boundaryConstsQuiet_of L3.interfaceSlotsCovered L3.interfaceGroupsQuiet

/-- Under MOD-15 a defined function's interface declaration has a const
parameter of an integer type exactly where its definition has one of that
type. -/
theorem boundaryConstTypes : BoundaryConstTypes := by
  intro pr l3 sel p u pass clean r sc sb scope defined hb j ty int
  obtain ⟨m, hm, f, d, fi, dI, rfl, rfl, memD, memB, kind, body, kindB, named, pair⟩ :=
    L3.boundaryPair pass clean scope defined hb
  rcases pair with same | ⟨rfl, graph, bodyless, headers⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact Iff.rfl
  · have both : L3.InterfacePair pr l3 sel p u m f d dI :=
      ⟨pass, hm, memD, memB, kind, body, kindB, named, graph, bodyless, headers⟩
    exact (L3.receivers_same both.params j int).symm

/-- The kinds of related parameters agree position by position. -/
private theorem L3.kinds_same {ps qs : List XParam} (rel : L3.Pointwise L3.ParamRel ps qs) :
    ps.map L3.kindOf = qs.map L3.kindOf := by
  induction rel with
  | nil => rfl
  | cons head _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    cases head <;> rfl

/-- Under MOD-15 a defined function's interface declaration has the header of
its definition. -/
theorem L3.boundaryHeaders {pr : Modules.Params} {l3 : L3Params} {sel : Modules.Select}
    {p : Modules.Program} {u : Modules.BoundUnit} (pass : L3.ModulesPass pr l3 sel p u)
    (clean : ∀ m ∈ p.unitModules, Modules.mod15 pr p m = []) {r : Modules.DeclRef} {sc sb : NameScope}
    (scope : L3.ScopeOf pr l3 p r sc) (defined : L3.Defined pr l3 p r sc)
    (hb : L3.boundaryScope pr l3 p r = some sb) : L3.header sb = L3.header sc := by
  obtain ⟨m, hm, f, d, fi, dI, rfl, rfl, memD, memB, kind, body, kindB, named, pair⟩ :=
    L3.boundaryPair pass clean scope defined hb
  rcases pair with same | ⟨rfl, graph, bodyless, headers⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    rfl
  · have both : L3.InterfacePair pr l3 sel p u m f d dI :=
      ⟨pass, hm, memD, memB, kind, body, kindB, named, graph, bodyless, headers⟩
    rw [L3.header_eq, L3.header_eq]
    exact L3.kinds_same both.params

/-- `RootArgumentsLiteral` from the application sources, which
`constApplicationSources` (ConstReceivers.lean) proves, and the module
verdicts, which are still open. -/
example (sources : ConstApplicationSources) (verdicts : ModuleVerdictSources) : RootArgumentsLiteral :=
  rootArgumentsLiteral_of (constsTraced_of sources) boundaryConstsQuiet verdicts inventoryConditionsGiveOnce

/-- `RootValuesConcrete` with both boundary statements supplied. -/
example (sources : ConstApplicationSources) (verdicts : ModuleVerdictSources) (ea : ExpandedArguments)
    (projection : ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.FieldProjection pr l3 p) :
    RootValuesConcrete :=
  rootValuesConcrete_of (constsTraced_of sources) boundaryConstsQuiet boundaryConstTypes sources verdicts ea
    projection

end Kernel
