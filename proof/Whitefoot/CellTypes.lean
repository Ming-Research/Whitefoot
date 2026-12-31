module

public import Whitefoot.TypeProof.Cells
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.Realize
public import Whitefoot.Equality

/-!
# The types chapter 9 reads are those chapter 7's cells judge

Chapter 9 reads an integer type's range, an enum's variants and the parts of
the success-or-failure enum (`TypeSys`); chapter 7 judges by a program's cells
which values a type has (`fitsTy`). `CellsMatchTypes` says that the two agree,
with the reading of a value's variant and of the two tags the dispatches use.
It gives `TypeValuesExact` (`CellsMatchTypes.exact`).

`L3.typeSys` reads the types from a program's own declarations, and
`L3.actualCells` meets the condition for it (`actualCellsMatch`).
`scalarOf_iff` says that the cells' scalars are those part L3 gives a
primitive type.
-/

@[expose] public section


namespace Kernel

/-- A program's cells, its types as chapter 9 reads them, the variant a value
shows and the tags of a success and of a failure agree [TYPE-1, PRE-1]. A
word is a `u64`. The values of an integer type are the integers of one width
and signedness in its range; a value of an enum holds, at its tag, the variant
it shows; and a value of the success-or-failure enum holds one value of its
success type or one of its failure type. The reading of a program owes it
(#762). -/
structure CellsMatchTypes {T : Type} [DecidableEq T] [TypeSys T] (tc : TypeCells T)
    (variantOf : T → Owned → Option String) (okTag errTag : Nat) : Prop where
  wordPrimitive : tc.primitive tc.word = true
  word : ∀ v, tc.scalar tc.word v = v.isInt 64 false
  integers : ∀ t lo hi, TypeSys.intRange t = some (lo, hi) → ∃ bits signed, ∀ v,
    fitsTy tc t v = true ↔ ∃ x, v = .int bits signed x ∧ lo ≤ x ∧ x ≤ hi
  variants : ∀ t vs, TypeSys.variants t = some vs → ∀ v, fitsTy tc t v = true →
    ∃ tag ps n, v = .agg false tag ps ∧ vs[tag]? = some n ∧ variantOf t v = some n
  results : ∀ t s e, TypeSys.resultParts t = some (s, e) → ∀ v, fitsTy tc t v = true →
    ∃ heap tag x, v = .agg heap tag (.full x .nil) ∧
      (tag = okTag ∧ fitsTy tc s x = true ∨ tag = errTag ∧ fitsTy tc e x = true)
  tags : okTag ≠ errTag

/-- The premise of chapter 9's theorems, from the condition. -/
theorem CellsMatchTypes.exact {T P : Type} [DecidableEq T] [TypeSys T] {tc : TypeCells T} {r : Realization T P}
    (h : CellsMatchTypes tc r.variantOf r.okTag r.errTag) : TypeValuesExact tc r := by
  intro t v fit
  refine ⟨fun lo hi range => ?_, fun vs vars => ?_, fun s e parts => ?_⟩
  · obtain ⟨bits, signed, iff⟩ := h.integers t lo hi range
    obtain ⟨x, rfl, low, high⟩ := (iff v).mp fit
    exact ⟨x, rfl, low, high⟩
  · obtain ⟨tag, ps, n, _, at_, is⟩ := h.variants t vs vars v fit
    exact ⟨n, is, List.mem_of_getElem? at_⟩
  · obtain ⟨heap, tag, x, is, tags⟩ := h.results t s e parts v fit
    exact ⟨heap, tag, x, is, tags.imp And.left And.left⟩

/-- What a fit says of the value, by the type's cells: a primitive's scalar, a
handle, or a node, which is of an enum's variant where the type is an enum. -/
theorem fits_cases {T : Type} [DecidableEq T] {tc : TypeCells T} {t : T} {v : Owned} (h : fitsTy tc t v = true) :
    (tc.primitive t = true ∧ tc.scalar t v = true) ∨ (tc.handle t = true ∧ ∃ o, v = .handle o) ∨
    ∃ heap tag parts, v = .agg heap tag parts ∧ tc.primitive t = false ∧ tc.handle t = false ∧
      (tc.elem t = none → tc.variants t ≠ [] → heap = false ∧ ∃ fs, (tc.variants t)[tag]? = some fs ∧
        partsFitF (fitsF tc v.size) [] 0 fs parts = true) := by
  unfold fitsTy at h
  have no : ([] : List Path).contains [] = false := rfl
  cases v with
  | int b s x =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact Or.inl h
  | float b x =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact Or.inl h
  | unit =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact Or.inl h
  | handle o =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr (Or.inl ⟨h, o, rfl⟩)
  | keyed s =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at h
  | agg heap tag parts =>
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨np, nh⟩, _⟩, body⟩ := h
    refine Or.inr (Or.inr ⟨heap, tag, parts, rfl, np, nh, fun noElem some_ => ?_⟩)
    rw [noElem] at body
    cases vs : tc.variants t with
    | nil => exact absurd vs some_
    | cons f fs =>
      rw [vs] at body
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at body
      obtain ⟨inline, body⟩ := body
      cases at_ : (f :: fs)[tag]? with
      | none =>
        rw [at_] at body
        simp at body
      | some gs =>
        rw [at_] at body
        exact ⟨inline, gs, rfl, body⟩

namespace L3

/-- The range of an integer type's values [TYPE-1]. -/
def intBounds (bits : Nat) (signed : Bool) : Int × Int :=
  if signed then (-((2 : Int) ^ (bits - 1)), (2 : Int) ^ (bits - 1) - 1) else (0, (2 : Int) ^ bits - 1)

theorem inRange_iff {bits : Nat} {signed : Bool} {x : Int} :
    inRange bits signed x = true ↔ (intBounds bits signed).1 ≤ x ∧ x ≤ (intBounds bits signed).2 := by
  cases signed with
  | true =>
    simp only [inRange, intBounds, ↓reduceIte, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, Int.le_sub_one_of_lt h.2⟩, fun h => ⟨h.1, Int.lt_of_le_sub_one h.2⟩⟩
  | false =>
    simp only [inRange, intBounds, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, Int.le_sub_one_of_lt h.2⟩, fun h => ⟨h.1, Int.lt_of_le_sub_one h.2⟩⟩

/-- Whether a type is the prelude's success-or-failure enum [PRE-1]. -/
def isResult : Ty → Bool
  | .named (.prelude n) _ _ _ => n == "Result"
  | _ => false

/-- What chapter 9 reads of a program's types, from its declarations. `carried`
gives the reads of the invariants a type carries, which are part L11's
(`carriedReads`). -/
@[reducible] def typeSys (inv : Inventory) (carried : Ty → String → Bool → List FootRead) : TypeSys Ty where
  intRange
    | .int bits signed => some (intBounds bits signed)
    | _ => none
  variants t := if (rowOf inv t).parts = .payloadFieldsOwned then inv.variantNames t else none
  resultParts t :=
    if isResult t = true ∧ (rowOf inv t).parts = .payloadFieldsOwned then
      match payloadTypes inv t with
      | [[s], [e]] => some (s, e)
      | _ => none
    else none
  rangeReferent t := t matches .run ..
  step := l3Step inv
  invariantReads := carried

/-- The variant a value of an enum holds, by its tag [PRE-1]. -/
def variantOf (inv : Inventory) (t : Ty) : Owned → Option String
  | .agg _ tag _ => (inv.variantNames t).bind (·[tag]?)
  | _ => none

/-- The tags of `Ok` and `Err`, the prelude enum's variants in order [PRE-1]. -/
def okTag : Nat := 0
def errTag : Nat := 1

theorem payloadTypes_enum {inv : Inventory} {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    {decl : Decl} (parts : (rowOf inv (.named d ts cs fs)).parts = .payloadFieldsOwned)
    (found : inv.find? d = some decl) : payloadTypes inv (.named d ts cs fs) =
      (decl.variantsByTag d).map fun v => v.fields.map fun f => f.ty.subst ts cs fs := by
  have at_ : inv.declOf (.named d ts cs fs) = some decl := found
  unfold payloadTypes
  rw [parts, at_]

theorem slotType_enum {inv : Inventory} {t : Ty} (parts : (rowOf inv t).parts = .payloadFieldsOwned) :
    slotType inv t = none := by
  unfold slotType elementType
  rw [parts]

theorem primitive_enum {inv : Inventory} {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (parts : (rowOf inv (.named d ts cs fs)).parts = .payloadFieldsOwned)
    (np : rowPrimitive inv (.named d ts cs fs) = false) : payloadTypes inv (.named d ts cs fs) ≠ [] := by
  intro nil
  simp [rowPrimitive, parts, nil] at np

/-- A value of an enum type is a node of one of its variants, in place. -/
theorem fits_enum [DecidableEq Ty] {inv : Inventory} {lengths : Owned → Option (List Nat)} {d : DeclId}
    {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (parts : (rowOf inv (.named d ts cs fs)).parts = .payloadFieldsOwned) {v : Owned}
    (fit : fitsTy (actualCells inv lengths) (.named d ts cs fs) v = true) :
    ∃ tag ps gs, v = .agg false tag ps ∧ (payloadTypes inv (.named d ts cs fs))[tag]? = some gs ∧
      partsFitF (fitsF (actualCells inv lengths) v.size) [] 0 gs ps = true := by
  rcases fits_cases fit with ⟨_, scalar⟩ | ⟨handle, _⟩ | ⟨heap, tag, ps, is, np, _, enum⟩
  · have : false = true := scalar
    cases this
  · have no := payload_not_handle inv _ parts
    have yes : rowHandle inv (.named d ts cs fs) = true := handle
    rw [no] at yes
    cases yes
  · obtain ⟨inline, gs, at_, fits⟩ := enum (slotType_enum parts) (primitive_enum parts np)
    subst inline
    exact ⟨tag, ps, gs, is, at_, fits⟩

/-- Parts that fit one type are one value of it. -/
private theorem one_part {T : Type} [DecidableEq T] {tc : TypeCells T} {n : Nat} {t : T} {ps : Parts}
    (h : partsFitF (fitsF tc n) [] 0 [t] ps = true) : ∃ x, ps = .full x .nil ∧ fitsTy tc t x = true := by
  cases ps with
  | nil => simp [partsFitF] at h
  | vacant r => simp [partsFitF, pathsUnder] at h
  | full x rest =>
    have none_ : pathsUnder [] 0 = [] := rfl
    have no : ([] : List Path).contains [] = false := rfl
    simp only [partsFitF, none_, no, Bool.false_or, Bool.and_eq_true] at h
    cases rest with
    | nil => exact ⟨x, rfl, FitEdit.fits_fuel ⟨n, h.1⟩ (Nat.lt_succ_self _)⟩
    | vacant r => simp [partsFitF] at h
    | full y r => simp [partsFitF] at h

/-- The cells part L3 gives a program's types match the types chapter 9
reads. -/
theorem actualCellsMatch [DecidableEq Ty] (inv : Inventory) (lengths : Owned → Option (List Nat))
    (carried : Ty → String → Bool → List FootRead) :
    letI := typeSys inv carried
    CellsMatchTypes (actualCells inv lengths) (variantOf inv) okTag errTag := by
  letI := typeSys inv carried
  refine ⟨rfl, fun _ => rfl, ?_, ?_, ?_, by decide⟩
  · intro t lo hi range
    cases t with
    | int bits signed =>
      have bounds : intBounds bits signed = (lo, hi) := Option.some.inj range
      have low : (intBounds bits signed).1 = lo := by rw [bounds]
      have high : (intBounds bits signed).2 = hi := by rw [bounds]
      refine ⟨bits, signed, fun v => ⟨fun fit => ?_, ?_⟩⟩
      · rcases fits_cases fit with ⟨_, scalar⟩ | ⟨handle, _⟩ | ⟨_, _, _, _, np, _, _⟩
        · obtain ⟨x, is, inr⟩ := Owned.isInt_iff.mp (show v.isInt bits signed = true from scalar)
          have := inRange_iff.mp inr
          rw [low, high] at this
          exact ⟨x, is, this⟩
        · have yes : rowHandle inv (.int bits signed) = true := handle
          rw [primitive_not_handle inv _ rfl] at yes
          cases yes
        · have : true = false := np
          cases this
      · rintro ⟨x, rfl, l, h⟩
        have p : (actualCells inv lengths).primitive (.int bits signed) = true := rfl
        have s : (actualCells inv lengths).scalar (.int bits signed) (.int bits signed x) = true :=
          Owned.isInt_iff.mpr ⟨x, rfl, inRange_iff.mpr (by rw [low, high]; exact ⟨l, h⟩)⟩
        simp [fitsTy, fitsF, p, s]
    | _ => cases range
  · intro t vs vars v fit
    have vars : (if (rowOf inv t).parts = .payloadFieldsOwned then inv.variantNames t else none) = some vs := vars
    split at vars
    · rename_i parts
      cases t with
      | named d ts cs fs =>
        obtain ⟨decl, found, names⟩ := Option.map_eq_some_iff.mp (show (inv.find? d).map _ = some vs from vars)
        obtain ⟨tag, ps, gs, is, at_, _⟩ := fits_enum parts fit
        rw [payloadTypes_enum parts found, List.getElem?_map] at at_
        obtain ⟨variant, held, _⟩ := Option.map_eq_some_iff.mp at_
        have name : vs[tag]? = some variant.name := by
          rw [← names, List.getElem?_map, held]
          rfl
        refine ⟨tag, ps, variant.name, is, name, ?_⟩
        subst is
        show (inv.variantNames (.named d ts cs fs)).bind (·[tag]?) = some variant.name
        rw [vars]
        exact name
      | _ => cases vars
    · cases vars
  · intro t s e parts v fit
    have parts : (if isResult t = true ∧ (rowOf inv t).parts = .payloadFieldsOwned then
        match payloadTypes inv t with
        | [[s], [e]] => some (s, e)
        | _ => none
      else none) = some (s, e) := parts
    split at parts
    · rename_i is_
      split at parts
      · rename_i a b types
        cases parts
        cases t with
        | named d ts cs fs =>
          obtain ⟨tag, ps, gs, is, at_, fits⟩ := fits_enum is_.2 fit
          rw [types] at at_
          rcases tag with _ | _ | tag
          · cases at_
            obtain ⟨x, rfl, fx⟩ := one_part fits
            exact ⟨false, 0, x, is, Or.inl ⟨rfl, fx⟩⟩
          · cases at_
            obtain ⟨x, rfl, fx⟩ := one_part fits
            exact ⟨false, 1, x, is, Or.inr ⟨rfl, fx⟩⟩
          · simp at at_
        | _ => cases is_.1
      · cases parts
    · cases parts

/-- Whether a type is a primitive: an integer, a float or `unit` [TYPE-1]. -/
def isPrimitive : Ty → Bool
  | .int .. | .float _ | .unit => true
  | _ => false

/-- The scalars of a primitive type's cell are the values part L3 gives it. -/
theorem scalarOf_iff {inv : Inventory} {t : Ty} {v : Owned} (prim : isPrimitive t = true) :
    scalarOf t v = true ↔ HasType inv t v := by
  cases t with
  | int bits signed =>
    constructor
    · intro h
      obtain ⟨x, rfl, inr⟩ := Owned.isInt_iff.mp (show v.isInt bits signed = true from h)
      exact .int bits signed x inr
    · intro h
      cases h with
      | int _ _ x inr => exact Owned.isInt_iff.mpr ⟨x, rfl, inr⟩
      | handle _ o release =>
        have no := primitive_not_handle inv (.int bits signed) rfl
        unfold rowHandle at no
        rw [release] at no
        cases no
  | float bits =>
    constructor
    · intro h
      cases v with
      | float b x =>
        simp only [scalarOf, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨eq, any⟩ := h
        subst eq
        obtain ⟨f, _, is⟩ := List.any_eq_true.mp any
        simp only [Bool.and_eq_true, beq_iff_eq] at is
        exact .float f _ x is.1 is.2
      | _ => cases h
    · intro h
      cases h with
      | float f _ x width is =>
        subst width
        simp only [scalarOf, beq_self_eq_true, Bool.true_and]
        refine List.any_eq_true.mpr ⟨f, ?_, ?_⟩
        · cases f <;> simp
        · simp [is]
      | handle _ o release =>
        have no := primitive_not_handle inv (.float bits) rfl
        unfold rowHandle at no
        rw [release] at no
        cases no
  | unit =>
    constructor
    · intro h
      cases v with
      | unit => exact .unit
      | _ => cases h
    · intro h
      cases h with
      | unit => rfl
      | handle _ o release =>
        have no := primitive_not_handle inv .unit rfl
        unfold rowHandle at no
        rw [release] at no
        cases no
  | _ => cases prim

end L3
end Kernel
