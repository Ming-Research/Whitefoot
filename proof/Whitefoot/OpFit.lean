module

public import Whitefoot.CellTypes
public import Whitefoot.OpProof.Values

/-!
# Fit and part L5's types at the operation rows

Chapter 7 judges a value by its type's cells (`fitsTy`); part L5 says which
type a row's result has with `HasType`. At the types the rows take and give,
the two are one judgment (`rowTy_fits_iff`): the numeric types, `Bool` and the
`Result` of a checked row [OP-17]. So a row applied to operands that fit their
types gives a result that fits its Result type (`result_fits`).

`==` and `!=` take every equality type [OP-16]. For an array, a struct or
another enum as an operand agreement is not proved; both judgments go into the
parts and compare a constant capacity with the one its type writes. These rows give a `Bool` whatever their
operands are, so their result fits with no premise on the operands.
-/

@[expose] public section


namespace Kernel
namespace L3

section Fit

variable [DecidableEq Ty] {inv : Inventory} {lengths : Owned → Option (List Nat)}

omit [DecidableEq Ty] in
/-- Parts fit a list of types exactly when they hold values of them, where the
two judgments agree at each type. -/
theorem parts_fit_iff {gs : List Ty}
    (each : ∀ g ∈ gs, ∀ w, fitsTy (actualCells inv lengths) g w = true ↔ HasType inv g w) :
    ∀ (ps : Parts) (n i : Nat), Parts.size ps ≤ n →
      (partsFitF (fitsF (actualCells inv lengths) n) [] i gs ps = true ↔ PartsTyped inv gs ps) := by
  induction gs with
  | nil =>
    intro ps n i _
    cases ps with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | vacant r => exact ⟨fun h => by simp [partsFitF] at h, fun h => nomatch h⟩
    | full w r => exact ⟨fun h => by simp [partsFitF] at h, fun h => nomatch h⟩
  | cons g gs ih =>
    intro ps n i size
    have none_ : pathsUnder [] i = [] := rfl
    have no : ([] : List Path).contains [] = false := rfl
    have rest := ih fun g' m => each g' (List.mem_cons_of_mem _ m)
    cases ps with
    | nil => exact ⟨fun h => by simp [partsFitF] at h, fun h => nomatch h⟩
    | vacant r => exact ⟨fun h => by simp [partsFitF, none_] at h, fun h => nomatch h⟩
    | full w r =>
      have bound : Owned.size w + Parts.size r + 1 ≤ n := by simpa only [Parts.size] using size
      simp only [partsFitF, none_, no, Bool.false_or, Bool.and_eq_true]
      constructor
      · intro h
        exact .cons g gs w r ((each g (List.mem_cons_self ..) w).mp
          (FitEdit.fits_fuel ⟨n, h.1⟩ (Nat.lt_succ_self _))) ((rest r n (i + 1) (by omega)).mp h.2)
      · intro h
        cases h with
        | cons _ _ _ _ head tail =>
          exact ⟨FitEdit.fits_fuel ⟨_, (each g (List.mem_cons_self ..) w).mpr head⟩ (by omega),
            (rest r n (i + 1) (by omega)).mpr tail⟩

/-- The two judgments agree at an enum's application where they agree at each
of its payload fields' types. -/
theorem fits_enum_iff {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {decl : Decl}
    (row : namedRow d cs = none) (found : inv.find? d = some decl) (kind : decl.kind = .enum)
    (payload : ∀ v ∈ decl.variantsByTag d, ∀ g ∈ v.fields.map (fun f => f.ty.subst ts cs fs),
      ∀ w, fitsTy (actualCells inv lengths) g w = true ↔ HasType inv g w) (v : Owned) :
    fitsTy (actualCells inv lengths) (.named d ts cs fs) v = true ↔ HasType inv (.named d ts cs fs) v := by
  have parts : (rowOf inv (.named d ts cs fs)).parts = .payloadFieldsOwned := rowOf_enum row found kind
  constructor
  · intro fit
    obtain ⟨tag, ps, gs, is, at_, fits⟩ := fits_enum parts fit
    rw [payloadTypes_enum parts found, List.getElem?_map] at at_
    obtain ⟨variant, held, eq⟩ := Option.map_eq_some_iff.mp at_
    subst eq is
    exact .enum_ d ts cs fs decl tag variant ps found parts held
      ((parts_fit_iff (payload variant (List.mem_of_getElem? held)) ps _ 0
        (by simp only [Owned.size]; omega)).mp fits)
  · intro has
    cases has with
    | struct_ _ _ _ _ decl' ps _ isParts _ =>
      rw [parts] at isParts
      cases isParts
    | fieldless _ _ _ _ isParts _ =>
      rw [parts] at isParts
      cases isParts
    | enum_ _ _ _ _ decl' tag variant ps found' _ held typed =>
      rw [found] at found'
      cases found'
      have types := payloadTypes_enum (ts := ts) (cs := cs) (fs := fs) parts found
      have at_ : (payloadTypes inv (.named d ts cs fs))[tag]? =
          some (variant.fields.map fun f => f.ty.subst ts cs fs) := by
        rw [types, List.getElem?_map, held]
        rfl
      have fits := (parts_fit_iff (lengths := lengths) (payload variant (List.mem_of_getElem? held)) ps
        (Owned.size (.agg false tag ps)) 0 (by simp only [Owned.size]; omega)).mpr typed
      have np : (actualCells inv lengths).primitive (.named d ts cs fs) = false := by
        show ((rowOf inv (.named d ts cs fs)).parts == .payloadFieldsOwned &&
          (payloadTypes inv (.named d ts cs fs)).isEmpty) = false
        cases all : payloadTypes inv (.named d ts cs fs) with
        | nil =>
          rw [all] at at_
          cases at_
        | cons _ _ => simp
      have nh : (actualCells inv lengths).handle (.named d ts cs fs) = false := payload_not_handle inv _ parts
      have nv : (actualCells inv lengths).entryView (.named d ts cs fs) = none := by
        show (if (rowOf inv (.named d ts cs fs)).parts == .entriesReached then _ else none) = none
        rw [parts]
        rfl
      have ne : (actualCells inv lengths).elem (.named d ts cs fs) = none := slotType_enum parts
      have vs : (actualCells inv lengths).variants (.named d ts cs fs) = payloadTypes inv (.named d ts cs fs) := rfl
      have no : ([] : List Path).contains [] = false := rfl
      have node : nodeFits (actualCells inv lengths) (.named d ts cs fs) false tag ps = true := by
        have noValue : (actualCells inv lengths).noValue (.named d ts cs fs) = false := np
        have cell : (actualCells inv lengths).cell (.named d ts cs fs) = false := by
          show isCell inv (.named d ts cs fs) = false
          unfold isCell
          rw [parts]
          rfl
        have ks : (actualCells inv lengths).keySet (.named d ts cs fs) = false :=
          payload_not_keySet inv _ parts
        have some_ : ((actualCells inv lengths).variants (.named d ts cs fs)).isEmpty = false := by
          rw [vs]
          cases all : payloadTypes inv (.named d ts cs fs) with
          | nil =>
            rw [all] at at_
            cases at_
          | cons _ _ => rfl
        simp [nodeFits, flagsFit, noValue, cell, ks, some_, ne]
      unfold fitsTy
      simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, np, nh, nv, ne, vs, node, Bool.not_false,
        Option.isNone_none, Bool.true_and]
      cases all : payloadTypes inv (.named d ts cs fs) with
      | nil =>
        rw [all] at at_
        cases at_
      | cons g gs =>
        rw [all] at at_
        simp only [at_]
        exact fits
    | array e n ps _ => simp [namedRow] at row
    | box e w _ => simp [namedRow] at row
    | handle _ o release =>
      have handle := payload_not_handle inv _ parts
      unfold rowHandle at handle
      rw [release] at handle
      cases handle

/-- The two judgments agree at a primitive type. -/
theorem fits_primitive_iff {t : Ty} (prim : isPrimitive t = true) (v : Owned) :
    fitsTy (actualCells inv lengths) t v = true ↔ HasType inv t v := by
  have p : (actualCells inv lengths).primitive t = true := by
    cases t <;> first | rfl | cases prim
  refine Iff.trans ⟨fun fit => ?_, fun s => ?_⟩ (scalarOf_iff (inv := inv) prim)
  · rcases fits_cases fit with ⟨_, scalar⟩ | ⟨handle, _⟩ | ⟨_, _, _, _, np, _, _⟩
    · exact scalar
    · have no : (actualCells inv lengths).handle t = false := primitive_not_handle inv t p
      rw [no] at handle
      cases handle
    · rw [p] at np
      cases np
  · have s' : (actualCells inv lengths).scalar t v = true := s
    cases v with
    | int _ _ _ => simp [fitsTy, fitsF, p, s']
    | float _ _ => simp [fitsTy, fitsF, p, s']
    | unit => simp [fitsTy, fitsF, p, s']
    | _ => cases t <;> first
      | (cases prim; done)
      | (cases s; done)

/-- The types the operation rows other than `==` and `!=` take and give, with
no type parameter in scope [OP-17]. -/
inductive RowTy : Ty → Prop where
  | primitive {t : Ty} : isPrimitive t = true → RowTy t
  | bool : RowTy Ty.bool
  | checked {t e : Ty} : isPrimitive t = true → e = Ty.overflow ∨ e = Ty.divError ∨ e = Ty.narrowError →
      RowTy (Ty.result t e)

/-- An enum of the prelude that takes no argument and whose variants hold
nothing. -/
private theorem fits_tag_iff (own : List (String × Decl)) {n : String} {decl : Decl}
    (named : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl))
    (row : namedRow (.prelude n) [] = none) (kind : decl.kind = .enum)
    (bare : ∀ v ∈ decl.variantsByTag (.prelude n), v.fields = []) (v : Owned) :
    fitsTy (actualCells (Inventory.of own) lengths) (Ty.prelude n) v = true ↔
      HasType (Inventory.of own) (Ty.prelude n) v := by
  refine fits_enum_iff row (Inventory.of_find?_prelude own named) kind (fun v m g mem => ?_) v
  rw [bare v m] at mem
  cases mem

/-- At a program's inventory a value fits a type the rows take or give exactly
when it is a value of it. -/
theorem rowTy_fits_iff (own : List (String × Decl)) {t : Ty} (is : RowTy t) (v : Owned) :
    fitsTy (actualCells (Inventory.of own) lengths) t v = true ↔ HasType (Inventory.of own) t v := by
  cases is with
  | primitive prim => exact fits_primitive_iff prim v
  | bool => exact fits_tag_iff own prelude_bool namedRow_bool rfl (by simp [Decl.variantsByTag]) v
  | @checked t e prim err =>
    have error : ∀ w, fitsTy (actualCells (Inventory.of own) lengths) e w = true ↔
        HasType (Inventory.of own) e w := by
      rcases err with rfl | rfl | rfl
      · exact fits_tag_iff own Values.prelude_overflow Values.namedRow_overflow rfl
          (by simp [Decl.variantsByTag])
      · exact fits_tag_iff own Values.prelude_divError Values.namedRow_divError rfl
          (by simp [Decl.variantsByTag])
      · exact fits_tag_iff own Values.prelude_narrowError Values.namedRow_narrowError rfl
          (by simp [Decl.variantsByTag])
    refine fits_enum_iff Values.namedRow_result (Inventory.of_find?_prelude own Values.prelude_result) rfl
      (fun variant m g mem => ?_) v
    have two : variant.fields = [{ name := "value", ty := Ty.param 0 }] ∨
        variant.fields = [{ name := "error", ty := Ty.param 1 }] := by
      rcases List.mem_cons.mp m with is | m
      · exact .inl (by rw [is])
      · exact .inr (by rw [List.mem_singleton.mp m])
    rcases two with fields | fields
    · rw [fields] at mem
      have : g = t := List.mem_singleton.mp mem
      subst this
      exact fits_primitive_iff prim
    · rw [fields] at mem
      have : g = e := List.mem_singleton.mp mem
      subst this
      exact error

end Fit

local instance : LawfulBEq Ty where
  eq_of_beq h := (Ty.beq_iff _ _).mp h
  rfl := (Ty.beq_iff _ _).mpr rfl

/-! ## The types each row takes and gives -/

/-- A row takes and gives only the types above. -/
def RowTypes (row : ScalarRow) : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (rt : Ty),
    row.admits inv [] o targs tys = some rt → (∀ t ∈ tys, RowTy t) ∧ RowTy rt

private theorem integer_primitive {t : Ty} (h : isIntegerTy [] t = true) : isPrimitive t = true := by
  cases t with
  | int _ _ => rfl
  | param k => simp [isIntegerTy, boundOf] at h
  | _ => cases h

private theorem signed_primitive {t : Ty} (h : isSignedIntTy t = true) : isPrimitive t = true := by
  cases t with
  | int _ _ => rfl
  | _ => cases h

private theorem float_primitive {t : Ty} (h : isFloatTy [] t = true) : isPrimitive t = true := by
  cases t with
  | float _ => rfl
  | param k => simp [isFloatTy, boundOf] at h
  | _ => cases h

private theorem numeric_primitive (d : NumTy) : isPrimitive d.ty = true := by
  cases d <;> rfl

private theorem endpoint_primitive {t : Ty} {x : NumTy} (h : x ∈ endpointInstances [] t) :
    isPrimitive t = true := by
  cases t with
  | int _ _ => rfl
  | float _ => rfl
  | param k => simp [endpointInstances, boundOf] at h
  | _ => simp [endpointInstances, NumTy.ofTy?] at h

private theorem pair_primitive {ts td : Ty} {p : NumTy × NumTy} (h : p ∈ convPairs [] ts td) :
    isPrimitive ts = true ∧ isPrimitive td = true := by
  have flat : p ∈ (endpointInstances [] ts).flatMap (fun x => (endpointInstances [] td).map (x, ·)) →
      isPrimitive ts = true ∧ isPrimitive td = true := by
    intro h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, _⟩ := List.mem_map.mp h
    exact ⟨endpoint_primitive hx, endpoint_primitive hy⟩
  unfold convPairs at h
  split at h
  · split at h
    · obtain ⟨x, hx, _⟩ := List.mem_map.mp h
      cases endpoint_primitive hx
    · exact flat h
  · exact flat h

/-- What a row's Result type is, of a primitive operand type. -/
abbrev Gives (res : Ty → Ty) : Prop := ∀ t, isPrimitive t = true → RowTy (res t)

private theorem two {t u : Ty} (ht : RowTy t) (hu : RowTy u) : ∀ x ∈ [t, u], RowTy x := by
  intro x m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ht
  · exact hu

private theorem one {t : Ty} (ht : RowTy t) : ∀ x ∈ [t], RowTy x := by
  intro x m
  exact List.mem_singleton.mp m ▸ ht

private theorem int2_types (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsInt2 res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsInt2 at h
  split at h
  · split at h
    · rename_i t u hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, int⟩, rfl⟩ := hc
      cases h
      have p := integer_primitive int
      exact ⟨two (.primitive p) (.primitive p), gives _ p⟩
    · cases h
  · cases h

private theorem int1_types (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsInt1 res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsInt1 at h
  split at h
  · split at h
    · rename_i t hc
      simp only [Bool.and_eq_true] at hc
      cases h
      have p := integer_primitive hc.2
      exact ⟨one (.primitive p), gives _ p⟩
    · cases h
  · cases h

private theorem signed1_types (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsSigned1 res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsSigned1 at h
  split at h
  · split at h
    · rename_i t hc
      simp only [Bool.and_eq_true] at hc
      cases h
      have p := signed_primitive hc.2
      exact ⟨one (.primitive p), gives _ p⟩
    · cases h
  · cases h

private theorem shift_types (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsShift res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsShift at h
  split at h
  · split at h
    · rename_i t u hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, int⟩, rfl⟩ := hc
      cases h
      have p := integer_primitive int
      exact ⟨two (.primitive p) (.primitive rfl), gives _ p⟩
    · cases h
  · cases h

private theorem float_types (k : Nat) (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsFloat k res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsFloat at h
  split at h
  · split at h
    · rename_i t ts hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨_, float⟩, _⟩, all⟩ := hc
      cases h
      have p := float_primitive float
      refine ⟨fun x m => ?_, gives _ p⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .primitive p
      · have : x = t := eq_of_beq (List.all_eq_true.mp all x m)
        subst this
        exact .primitive p
    · cases h
  · cases h

private theorem bool_types (k : Nat) {row : ScalarRow} (is : row.admits = admitsBool k) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  simp only [admitsBool] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    refine ⟨fun x m => ?_, .bool⟩
    have : x = Ty.bool := eq_of_beq (List.all_eq_true.mp hc.2 x m)
    subst this
    exact .bool
  · cases h

private theorem bswap_types {row : ScalarRow} (is : row.admits = admitsBswap) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsBswap at h
  split at h
  · split at h
    · split at h
      · cases h
        exact ⟨one (.primitive rfl), .primitive rfl⟩
      · cases h
    · cases h
  · cases h

private theorem conv_types (k : ConvClass) {row : ScalarRow}
    (is : row.admits = admitsConv (selectsClass k)) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsConv at h
  split at h
  · split at h
    · rename_i ts td t hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨sel, rfl⟩ := hc
      cases h
      obtain ⟨p, mem, _⟩ := List.any_eq_true.mp sel
      have prim := pair_primitive mem
      exact ⟨one (.primitive prim.1), .primitive prim.2⟩
    · cases h
  · cases h

private theorem anyConv_types (ok : NumTy → NumTy → Bool) (res : Ty → Ty) (gives : Gives res)
    {row : ScalarRow} (is : row.admits = admitsAnyConv ok res) : RowTypes row := by
  intro inv o targs tys rt h
  rw [is] at h
  unfold admitsAnyConv at h
  split at h
  · rename_i ts td t
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨some_, _⟩, rfl⟩ := hc
      cases h
      cases pairs : convPairs [] t td with
      | nil =>
        rw [pairs] at some_
        cases some_
      | cons p rest =>
        have prim := pair_primitive (p := p) (by rw [pairs]; exact List.mem_cons_self ..)
        exact ⟨one (.primitive prim.1), gives _ prim.2⟩
    · cases h
  · cases h

private theorem reinterpretInt_types : RowTypes rowReinterpretInt := by
  intro inv o targs tys rt h
  simp only [rowReinterpretInt] at h
  split at h
  · split at h
    · rename_i s d t _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, rfl⟩ := hc
      cases h
      exact ⟨one (.primitive rfl), .primitive rfl⟩
    · cases h
  · cases h

private theorem reinterpretFloat_types : RowTypes rowReinterpretFloat := by
  intro inv o targs tys rt h
  simp only [rowReinterpretFloat] at h
  split at h
  · split at h
    · rename_i s d t _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, rfl⟩ := hc
      cases h
      exact ⟨one (.primitive (numeric_primitive s)), .primitive (numeric_primitive d)⟩
    · cases h
  · cases h

private theorem fconst_types : RowTypes rowFconst := by
  intro inv o targs tys rt h
  simp only [rowFconst] at h
  split at h
  · split at h
    · rename_i hc
      cases h
      exact ⟨fun _ m => (nomatch m), .primitive (float_primitive hc)⟩
    · cases h
  · cases h

private theorem same : Gives id := fun _ p => .primitive p
private theorem truth : Gives fun _ => Ty.bool := fun _ _ => .bool
private theorem overflow : Gives fun t => Ty.result t Ty.overflow := fun _ p => .checked p (.inl rfl)
private theorem divError : Gives fun t => Ty.result t Ty.divError := fun _ p => .checked p (.inr (.inl rfl))
private theorem narrow : Gives fun t => Ty.result t Ty.narrowError := fun _ p => .checked p (.inr (.inr rfl))
private theorem count : Gives fun _ => Ty.u32 := fun _ _ => .primitive rfl

private theorem cvtChecked_types : RowTypes rowCvtChecked :=
  anyConv_types (fun _ _ => true) (fun d => Ty.result d Ty.narrowError) narrow (by unfold rowCvtChecked; rfl)
private theorem cvtDefined_types : RowTypes rowCvtDefined :=
  anyConv_types (fun _ _ => true) (fun _ => Ty.bool) truth (by unfold rowCvtDefined; rfl)
private theorem cvtWrap_types : RowTypes rowCvtWrap :=
  anyConv_types (fun s d => s.isInt && d.isInt) id same (by unfold rowCvtWrap; rfl)
private theorem cvtNearest_types : RowTypes rowCvtNearest :=
  anyConv_types (fun _ d => !d.isInt) id same (by unfold rowCvtNearest; rfl)

private theorem scalarRows_types : ∀ row ∈ scalarRows, row.ops = [.eq, .ne] ∨ RowTypes row := by
  intro row h
  simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl rfl
    | exact .inr (int2_types id same rfl)
    | exact .inr (int2_types _ truth rfl)
    | exact .inr (int2_types _ overflow rfl)
    | exact .inr (int2_types _ divError rfl)
    | exact .inr (signed1_types id same rfl)
    | exact .inr (signed1_types _ truth rfl)
    | exact .inr (signed1_types _ overflow rfl)
    | exact .inr (int1_types id same rfl)
    | exact .inr (int1_types _ count rfl)
    | exact .inr (shift_types id same rfl)
    | exact .inr (shift_types _ truth rfl)
    | exact .inr (float_types 1 id same rfl)
    | exact .inr (float_types 2 id same rfl)
    | exact .inr (float_types 2 _ truth rfl)
    | exact .inr (float_types 3 id same rfl)
    | exact .inr (bool_types 1 rfl)
    | exact .inr (bool_types 2 rfl)
    | exact .inr (bswap_types rfl)
    | exact .inr (conv_types _ rfl)
    | exact .inr cvtChecked_types
    | exact .inr cvtDefined_types
    | exact .inr cvtWrap_types
    | exact .inr cvtNearest_types
    | exact .inr reinterpretInt_types
    | exact .inr reinterpretFloat_types
    | exact .inr fconst_types

/-- The row a family selects takes and gives only the types above, but for
`==` and `!=`. -/
theorem select_types {inv : Inventory} {o : Op} {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    (h : o.select? inv [] targs tys = some (row, rt)) (ne : o ≠ .eq) (nn : o ≠ .ne) :
    (∀ t ∈ tys, RowTy t) ∧ RowTy rt := by
  obtain ⟨mem, ops, admits⟩ := Op.select?_some h
  rcases scalarRows_types row mem with eq | types
  · rw [eq] at ops
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ops
    rcases ops with rfl | rfl
    · exact absurd rfl ne
    · exact absurd rfl nn
  · exact types inv o targs tys rt admits

/-- A row applied to operands that fit their types gives a result that fits its
Result type [OP-17]. -/
theorem result_fits [DecidableEq Ty] (own : List (String × Decl)) {lengths : Owned → Option (List Nat)} {o : Op}
    {targs tys : List Ty} {row : ScalarRow} {rt : Ty} {vs : List Owned} {v : Owned}
    (h : o.select? (Inventory.of own) [] targs tys = some (row, rt)) (count : tys.length = vs.length)
    (operands : ∀ p ∈ tys.zip vs, fitsTy (actualCells (Inventory.of own) lengths) p.1 p.2 = true)
    (value : row.eval o targs vs = some v) :
    fitsTy (actualCells (Inventory.of own) lengths) rt v = true := by
  by_cases eq : row.ops = [.eq, .ne]
  · obtain ⟨mem, _, admits⟩ := Op.select?_some h
    have is : row = rowEq := by
      simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | rfl
        | exact absurd eq (by decide)
    subst is
    have bool : rt = Ty.bool := Values.admitsEq_rt (show admitsEq (Inventory.of own) [] o targs tys = some rt from admits)
    subst bool
    obtain ⟨d, _, _, is⟩ := ScalarRow.eval_some value
    subst is
    have truth : ∀ b, fitsTy (actualCells (Inventory.of own) lengths) Ty.bool (Owned.bool b) = true :=
      fun b => (rowTy_fits_iff own .bool _).mpr (hasType_bool own b)
    simp only [rowEq]
    split <;> exact truth _
  · obtain ⟨mem, _, admits⟩ := Op.select?_some h
    have types := ((scalarRows_types row mem).resolve_left eq) _ _ _ _ _ admits
    exact (rowTy_fits_iff own types.2 v).mpr (resultsInResultType own o targs tys row rt vs v h
      ⟨count, fun p m => (rowTy_fits_iff own (types.1 p.1 (List.of_mem_zip m).1) p.2).mp (operands p m)⟩ value)

end L3
end Kernel
