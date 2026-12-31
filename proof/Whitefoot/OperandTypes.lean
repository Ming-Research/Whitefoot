module

public import Whitefoot.OpFit
public import Whitefoot.OpProof.Groups

/-! # The operand types of a row that gives facts [OP-17]

A row whose result is an integer or the `Result` of a checked operation takes
numeric operands alone. Its operands are then of types that every inventory
reads in one way, and an integer among them is one of the eight of the table. -/

@[expose] public section


namespace Kernel.OperationFacts

local instance : LawfulBEq Ty where
  eq_of_beq h := (Ty.beq_iff _ _).mp h
  rfl := (Ty.beq_iff _ _).mpr rfl

/-- One of the ten numeric types. -/
def Numeric (t : Ty) : Prop := ∃ n, NumTy.ofTy? t = some n

theorem numeric_ty (n : NumTy) : Numeric n.ty := by
  refine ⟨n, ?_⟩
  cases n with
  | int i =>
    show (IntTy.ofShape? i.bits i.signed).map NumTy.int = some (.int i)
    rw [IntTy.ofShape?_self]
    rfl
  | float f => cases f <;> rfl

theorem Numeric.primitive {t : Ty} (h : Numeric t) : L3.isPrimitive t = true := by
  obtain ⟨n, hn⟩ := h
  cases t with
  | int _ _ => rfl
  | float _ => rfl
  | _ => cases hn

private theorem integer_numeric {t : Ty} (h : isIntegerTy [] t = true) : Numeric t := by
  cases t with
  | int b s =>
    have h : (IntTy.ofShape? b s).isSome = true := h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    exact ⟨.int i, congrArg (Option.map NumTy.int) hi⟩
  | param k => simp [isIntegerTy, boundOf] at h
  | _ => cases h

private theorem signed_numeric {t : Ty} (h : isSignedIntTy t = true) : Numeric t := by
  cases t with
  | int b s =>
    cases s with
    | false => cases h
    | true => exact integer_numeric (t := .int b true) h
  | _ => cases h

private theorem float_numeric {t : Ty} (h : isFloatTy [] t = true) : Numeric t := by
  cases t with
  | float b =>
    have h : (FloatFmt.ofWidth? b).isSome = true := h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
    exact ⟨.float f, congrArg (Option.map NumTy.float) hf⟩
  | param k => simp [isFloatTy, boundOf] at h
  | _ => cases h

private theorem endpoint_numeric {t : Ty} {x : NumTy} (h : x ∈ endpointInstances [] t) : Numeric t := by
  cases t with
  | int b s =>
    have h : x ∈ (NumTy.ofTy? (.int b s)).toList := h
    exact ⟨x, by simpa using h⟩
  | float b =>
    have h : x ∈ (NumTy.ofTy? (.float b)).toList := h
    exact ⟨x, by simpa using h⟩
  | param k => simp [endpointInstances, boundOf] at h
  | _ => simp [endpointInstances, NumTy.ofTy?] at h

private theorem pair_numeric {ts td : Ty} {p : NumTy × NumTy} (h : p ∈ convPairs [] ts td) :
    Numeric ts ∧ Numeric td := by
  have flat : p ∈ (endpointInstances [] ts).flatMap (fun x => (endpointInstances [] td).map (x, ·)) →
      Numeric ts ∧ Numeric td := by
    intro h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, _⟩ := List.mem_map.mp h
    exact ⟨endpoint_numeric hx, endpoint_numeric hy⟩
  unfold convPairs at h
  split at h
  · split at h
    · obtain ⟨x, hx, _⟩ := List.mem_map.mp h
      obtain ⟨_, bad⟩ := endpoint_numeric hx
      cases bad
    · exact flat h
  · exact flat h

/-- What the operand cell of a row says of its types. A row over other
operands gives a `Bool` and is not checked. -/
def Operands (row : ScalarRow) : Prop :=
  ∀ (op : Op) (targs tys : List Ty) (rt : Ty), row.ops.contains op = true →
    row.admits (Inventory.of []) [] op targs tys = some rt →
      ((∀ t ∈ tys, Numeric t) ∧ L3.RowTy rt) ∨ (op.isChecked = false ∧ rt = Ty.bool)

private abbrev Gives (res : Ty → Ty) : Prop := ∀ t, Numeric t → L3.RowTy (res t)

private theorem one {t : Ty} (h : Numeric t) : ∀ x ∈ [t], Numeric x := by
  intro x mem
  exact List.mem_singleton.mp mem ▸ h

private theorem two {t u : Ty} (ht : Numeric t) (hu : Numeric u) : ∀ x ∈ [t, u], Numeric x := by
  intro x mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ht
  · exact hu

private theorem int2 (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsInt2 res) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsInt2 at h
  split at h
  · split at h
    · rename_i t u hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, int⟩, rfl⟩ := hc
      cases h
      have p := integer_numeric int
      exact .inl ⟨two p p, gives _ p⟩
    · cases h
  · cases h

private theorem int1 (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsInt1 res) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsInt1 at h
  split at h
  · split at h
    · rename_i t hc
      simp only [Bool.and_eq_true] at hc
      cases h
      have p := integer_numeric hc.2
      exact .inl ⟨one p, gives _ p⟩
    · cases h
  · cases h

private theorem signed1 (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsSigned1 res) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsSigned1 at h
  split at h
  · split at h
    · rename_i t hc
      simp only [Bool.and_eq_true] at hc
      cases h
      have p := signed_numeric hc.2
      exact .inl ⟨one p, gives _ p⟩
    · cases h
  · cases h

private theorem shift (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsShift res) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsShift at h
  split at h
  · split at h
    · rename_i t u hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, int⟩, rfl⟩ := hc
      cases h
      have p := integer_numeric int
      exact .inl ⟨two p (numeric_ty (.int .u32)), gives _ p⟩
    · cases h
  · cases h

private theorem float (k : Nat) (res : Ty → Ty) (gives : Gives res) {row : ScalarRow}
    (is : row.admits = admitsFloat k res) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsFloat at h
  split at h
  · split at h
    · rename_i t ts hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨_, float⟩, _⟩, all⟩ := hc
      cases h
      have p := float_numeric float
      refine .inl ⟨fun x mem => ?_, gives _ p⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact p
      · have : x = t := eq_of_beq (List.all_eq_true.mp all x mem)
        subst this
        exact p
    · cases h
  · cases h

private theorem truth (k : Nat) {row : ScalarRow} (is : row.admits = admitsBool k)
    (plain : ∀ op, row.ops.contains op = true → op.isChecked = false) : Operands row := by
  intro op targs tys rt known h
  rw [is] at h
  simp only [admitsBool] at h
  split at h
  · cases h
    exact .inr ⟨plain op known, rfl⟩
  · cases h

private theorem equal : Operands rowEq := by
  intro op targs tys rt known h
  have same : admitsEq (Inventory.of []) [] op targs tys = some rt := h
  refine .inr ⟨?_, Values.admitsEq_rt (o := op) same⟩
  have known : op = .eq ∨ op = .ne := by simpa [rowEq] using known
  rcases known with rfl | rfl <;> rfl

private theorem bswap : Operands rowIbswap := by
  intro op targs tys rt _ h
  change admitsBswap (Inventory.of []) [] op targs tys = some rt at h
  unfold admitsBswap at h
  split at h
  · split at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        have p := integer_numeric hc.1.2
        exact .inl ⟨one p, .primitive rfl⟩
      · cases h
    · cases h
  · cases h

private theorem converted (k : ConvClass) {row : ScalarRow}
    (is : row.admits = admitsConv (selectsClass k)) : Operands row := by
  intro op targs tys rt _ h
  rw [is] at h
  unfold admitsConv at h
  split at h
  · split at h
    · rename_i ts td t hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨sel, rfl⟩ := hc
      cases h
      obtain ⟨p, mem, _⟩ := List.any_eq_true.mp sel
      have both := pair_numeric mem
      exact .inl ⟨one both.1, .primitive both.2.primitive⟩
    · cases h
  · cases h

private theorem any_converted (ok : NumTy → NumTy → Bool) (res : Ty → Ty) (gives : Gives res)
    {row : ScalarRow} (is : row.admits = admitsAnyConv ok res) : Operands row := by
  intro op targs tys rt _ h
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
        have both := pair_numeric (p := p) (by rw [pairs]; exact List.mem_cons_self ..)
        exact .inl ⟨one both.1, gives _ both.2⟩
    · cases h
  · cases h

private theorem reinterpret_int : Operands rowReinterpretInt := by
  intro op targs tys rt _ h
  simp only [rowReinterpretInt] at h
  split at h
  · split at h
    · rename_i s d t _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, rfl⟩ := hc
      cases h
      exact .inl ⟨one (numeric_ty (.int s)), .primitive rfl⟩
    · cases h
  · cases h

private theorem reinterpret_float : Operands rowReinterpretFloat := by
  intro op targs tys rt _ h
  simp only [rowReinterpretFloat] at h
  split at h
  · split at h
    · rename_i s d t _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, rfl⟩ := hc
      cases h
      exact .inl ⟨one (numeric_ty s), .primitive (numeric_ty d).primitive⟩
    · cases h
  · cases h

private theorem constant : Operands rowFconst := by
  intro op targs tys rt _ h
  simp only [rowFconst] at h
  split at h
  · split at h
    · rename_i hc
      cases h
      exact .inl ⟨fun _ mem => (nomatch mem), .primitive (float_numeric hc).primitive⟩
    · cases h
  · cases h

private theorem same : Gives id := fun _ p => .primitive p.primitive
private theorem bool : Gives fun _ => Ty.bool := fun _ _ => .bool
private theorem overflow : Gives fun t => Ty.result t Ty.overflow := fun _ p => .checked p.primitive (.inl rfl)
private theorem divError : Gives fun t => Ty.result t Ty.divError :=
  fun _ p => .checked p.primitive (.inr (.inl rfl))
private theorem narrow : Gives fun t => Ty.result t Ty.narrowError :=
  fun _ p => .checked p.primitive (.inr (.inr rfl))
private theorem count : Gives fun _ => Ty.u32 := fun _ _ => .primitive rfl

private theorem converted_checked : Operands rowCvtChecked :=
  any_converted (fun _ _ => true) (fun d => Ty.result d Ty.narrowError) narrow (by unfold rowCvtChecked; rfl)
private theorem converted_defined : Operands rowCvtDefined :=
  any_converted (fun _ _ => true) (fun _ => Ty.bool) bool (by unfold rowCvtDefined; rfl)
private theorem converted_wrap : Operands rowCvtWrap :=
  any_converted (fun s d => s.isInt && d.isInt) id same (by unfold rowCvtWrap; rfl)
private theorem converted_nearest : Operands rowCvtNearest :=
  any_converted (fun _ d => !d.isInt) id same (by unfold rowCvtNearest; rfl)

private theorem bool_two : Operands rowBool2 := truth 2 rfl fun op known => by
  have known : op = .band ∨ op = .bor ∨ op = .bxor := by simpa [rowBool2] using known
  rcases known with rfl | rfl | rfl <;> rfl

private theorem bool_one : Operands rowBnot := truth 1 rfl fun op known => by
  have known : op = .bnot := by simpa [rowBnot] using known
  rw [known] <;> rfl

private theorem exact_operands : ∀ row ∈ exactRows, Operands row := by
  intro row mem
  simp only [exactRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact int2 id same rfl
    | exact int2 _ bool rfl
    | exact int2 _ overflow rfl
    | exact int2 _ divError rfl
    | exact signed1 id same rfl
    | exact signed1 _ bool rfl
    | exact signed1 _ overflow rfl
    | exact shift id same rfl
    | exact shift _ bool rfl

private theorem other_operands : ∀ row ∈ intOtherRows, Operands row := by
  intro row mem
  simp only [intOtherRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact int2 id same rfl
    | exact int2 _ bool rfl
    | exact signed1 id same rfl
    | exact int1 id same rfl
    | exact int1 _ count rfl
    | exact shift id same rfl
    | exact bswap

private theorem rest_operands : ∀ row ∈ restRows, Operands row := by
  intro row mem
  simp only [restRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact equal
    | exact bool_two
    | exact bool_one
    | exact float 1 id same rfl
    | exact float 2 id same rfl
    | exact float 2 _ bool rfl
    | exact float 3 id same rfl
    | exact converted _ rfl
    | exact converted_checked
    | exact converted_defined
    | exact converted_wrap
    | exact converted_nearest
    | exact reinterpret_int
    | exact reinterpret_float
    | exact constant

/-- The operands and the result of a row whose result is an integer or that
is checked. -/
theorem loud_types {op : Op} {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    (selected : op.select? (Inventory.of []) [] targs tys = some (row, rt))
    (loud : op.isChecked = true ∨ rt ≠ Ty.bool) : (∀ t ∈ tys, Numeric t) ∧ L3.RowTy rt := by
  obtain ⟨mem, known, admitted⟩ := Op.select?_some selected
  have at_row : Operands row := by
    rcases scalarRows_grouped row mem with h | h | h
    · exact exact_operands row h
    · exact other_operands row h
    · exact rest_operands row h
  rcases at_row op targs tys rt known admitted with ok | ⟨plain, truth⟩
  · exact ok
  · rcases loud with checked | other
    · rw [plain] at checked
      cases checked
    · exact absurd truth other

#print axioms loud_types

end Kernel.OperationFacts
