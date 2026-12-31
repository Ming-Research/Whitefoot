module

public import Whitefoot.ReadProgram.RowReading
public import Whitefoot.ReadProgram.RowSelection
public import Whitefoot.ReadProgram.ParallelLaws

/-! # Transport of operation results to the reader's cells -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3
local instance : DecidableEq Ty := Ty.decEq

abbrev base := actualCells (Inventory.of []) segmentOps.lengths

def Same (cells : TypeCells Ty) (t : Ty) : Prop :=
  ∀ n v, fitsF cells n t v [] = fitsF base n t v []

abbrev extended (rest : List (DeclId × Decl)) (order : EntryOrder) :=
  { actualCells ⟨Prelude.decls ++ rest⟩ segmentOps.lengths with entryOrder := order }

variable (rest : List (DeclId × Decl)) (order : EntryOrder)

private theorem scalarSame {tc : TypeCells Ty} {t : Ty}
    (yes : tc.primitive t = true) (yes' : base.primitive t = true)
    (no : tc.handle t = base.handle t) (values : tc.scalar t = base.scalar t) : Same tc t := by
  intro n v
  cases n with
  | zero => rfl
  | succ n =>
    cases v <;> rw [fitsF, fitsF] <;> simp only [yes, yes', no, values, Bool.not_true, Bool.false_and]

private theorem scalar {t : Ty} (prim : isPrimitive t = true) : Same (extended rest order) t := by
  have yes : (extended rest order).primitive t = true := by cases t <;> first | rfl | contradiction
  have yes' : base.primitive t = true := by cases t <;> first | rfl | contradiction
  have no : (extended rest order).handle t = base.handle t := by
    have rows : ∀ i j, rowOf i t = rowOf j t := by
      intro i j
      cases t <;> first | contradiction | (unfold rowOf; split <;> first | contradiction | rfl)
    exact congrArg (fun r : TypeRow => r.release == .handle)
      (rows ⟨Prelude.decls ++ rest⟩ (Inventory.of []))
  exact scalarSame yes yes' no rfl

structure EnumCells (tc : TypeCells Ty) (t : Ty) (vs : List (List Ty)) : Prop where
  prim : tc.primitive t = false
  handle : tc.handle t = false
  entry : (tc.entryView t).isNone = true
  elem : tc.elem t = none
  noValue : tc.noValue t = false
  cell : tc.cell t = false
  key : tc.keySet t = false
  variants : tc.variants t = vs

private theorem enumFit {tc : TypeCells Ty} {t : Ty} {us : List Ty} {vs : List (List Ty)}
    (cells : EnumCells tc t (us :: vs)) (n : Nat) (h : Bool) (k : Nat) (ps : Kernel.Parts) :
    fitsF tc (n+1) t (.agg h k ps) [] =
      ((h == false) && !h && (match (us :: vs)[k]? with
        | some fs => partsFitF (fitsF tc n) [] 0 fs ps
        | none => false)) := by
  rw [fitsF]
  simp [cells.prim, cells.handle, cells.entry, nodeFits, flagsFit, cells.elem, cells.cell,
    cells.key, cells.noValue, cells.variants]
  cases (us :: vs)[k]? <;> rfl

private theorem enumSame {tc : TypeCells Ty} {t : Ty} {us : List Ty} {vs : List (List Ty)}
    (here : EnumCells tc t (us :: vs)) (there : EnumCells base t (us :: vs))
    (all : ∀ fs ∈ us :: vs, ∀ u ∈ fs, Same tc u) : Same tc t := by
  intro n v
  cases n with
  | zero => rfl
  | succ n =>
    cases v with
    | agg h k ps =>
      rw [enumFit here, enumFit there]
      cases ht : (us :: vs)[k]? with
      | none => rfl
      | some fs =>
        have each := all fs (List.mem_of_getElem? ht)
        suffices same : ∀ i, partsFitF (fitsF tc n) [] i fs ps = partsFitF (fitsF base n) [] i fs ps by
          simp only [same]
        clear ht
        induction fs generalizing ps with
        | nil => intro i; cases ps <;> rfl
        | cons a fs ih =>
          intro i
          cases ps with
          | nil => rfl
          | vacant ps => rfl
          | full w ps =>
            have head := each a List.mem_cons_self n w
            have tail := ih ps (fun u m => each u (List.mem_cons_of_mem _ m)) (i+1)
            simp only [partsFitF, show pathsUnder [] i = [] from rfl, head, tail]
    | _ => rw [fitsF, fitsF] <;> simp only [here.prim, there.prim, here.handle, there.handle, Bool.false_and]

private theorem bare {t : Ty}
    (tag : t = Ty.bool ∨ t = Ty.overflow ∨ t = Ty.divError ∨ t = Ty.narrowError) :
    Same (extended rest order) t := by
  rcases tag with rfl | rfl | rfl | rfl
  · apply enumSame (us := []) (vs := [[]]) <;> first | constructor <;> rfl | simp
  · apply enumSame (us := []) (vs := []) <;> first | constructor <;> rfl | simp
  · apply enumSame (us := []) (vs := [[]]) <;> first | constructor <;> rfl | simp
  · apply enumSame (us := []) (vs := []) <;> first | constructor <;> rfl | simp

private theorem result {t e : Ty} (ok : Same (extended rest order) t)
    (err : Same (extended rest order) e) : Same (extended rest order) (Ty.result t e) := by
  apply enumSame (us := [t]) (vs := [[e]])
  · constructor <;> rfl
  · constructor <;> rfl
  · simp [ok, err]

private theorem rowFits {I : ChapterInput} (inv : ProgramInventory I.inv) {t : Ty}
    (ty : RowTy t) (v : Owned) : fitsTy I.cells t v = fitsTy base t v := by
  obtain ⟨ds, h⟩ := inv
  have e : I.cells = extended (Host.decls ++ ds.map (fun (m,n,d) => (DeclId.program m n,d))) I.order := by
    unfold ChapterInput.cells extended
    have hi : I.inv = ⟨Prelude.decls ++ (Host.decls ++ ds.map (fun (m,n,d) => (DeclId.program m n,d)))⟩ := by
      rw [← List.append_assoc, ← h]
    rw [hi]
  rw [e]
  cases ty with
  | primitive p => exact scalar _ _ p _ v
  | bool => exact bare _ _ (.inl rfl) _ v
  | checked p er => exact result _ _ (scalar _ _ p) (bare _ _ (.inr er)) _ v


private theorem toBase {I : ChapterInput} (inv : ProgramInventory I.inv)
    {ts : List Ty} {ws : List Owned} (types : ∀ t ∈ ts, RowTy t) (fit : allFit I.cells ts ws = true) :
    ts.length = ws.length ∧ ∀ p ∈ ts.zip ws, fitsTy base p.1 p.2 = true := by
  induction ts generalizing ws with
  | nil => cases ws <;> simp_all [allFit]
  | cons t ts ih =>
    cases ws with
    | nil => cases fit
    | cons w ws =>
      have both := Bool.and_eq_true_iff.mp (show (fitsTy I.cells t w && allFit I.cells ts ws) = true from fit)
      obtain ⟨size, tail⟩ := ih (fun u m => types u (List.mem_cons_of_mem _ m)) both.2
      refine ⟨congrArg Nat.succ size, ?_⟩
      intro p mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (rowFits inv (types t List.mem_cons_self) w).symm.trans both.1
      · exact tail p mem

/-- Equality can test declarations of the particular program. The other
families select on scalar types alone. -/
def scalarLookup (I : ChapterInput) : Lookup := fun name args ts => do
  let tys ← args.mapM numTyNamed?
  let some (.op op) := OpFamily.ofSpelling? name | none
  let inv := if op == .eq || op == .ne then I.inv else Inventory.of []
  (op.select? inv [] tys ts).map Prod.snd

set_option maxHeartbeats 1600000 in
private theorem selection {op : Op} (other : ¬ (op = .eq ∨ op = .ne))
    (inv : Inventory) (args ts : List Ty) :
    op.select? inv [] args ts = op.select? (Inventory.of []) [] args ts := by
  cases op <;> first | rfl | exact (other (.inl rfl)).elim | exact (other (.inr rfl)).elim

/-- The lookup is exactly the chapter six lookup at the concrete types.
Only equality can consult declarations when selecting a row. -/
theorem scalarLookup_eq (I : ChapterInput) (name : String) (args : List String) (ts : List Ty) :
    scalarLookup I name args ts =
      (args.mapM numTyNamed?).bind fun tys => opRowType I.inv [] name tys ts := by
  unfold scalarLookup opRowType
  cases args.mapM numTyNamed? <;> try rfl
  cases OpFamily.ofSpelling? name <;> try rfl
  rename_i family
  cases family <;> try rfl
  rename_i op
  by_cases eq : op = .eq ∨ op = .ne
  · rcases eq with rfl | rfl <;> rfl
  · simp only [Bool.or_eq_true, beq_iff_eq, ite_eq_right eq, Option.bind_some,
      selection eq]
    rfl

theorem truthFits {I : ChapterInput} (inv : ProgramInventory I.inv) (b : Bool) :
    fitsTy I.cells Ty.bool (Owned.bool b) = true := by
  rw [rowFits inv .bool]
  exact (rowTy_fits_iff [] .bool _).mpr (hasType_bool [] b)

theorem scalarResults {I : ChapterInput} (inv : ProgramInventory I.inv) :
    ResultsFit (scalarLookup I) I := by
  intro name args ts t ws w ans fit applied
  unfold scalarLookup at ans
  obtain ⟨tys, numeric, ans⟩ := Option.bind_eq_some_iff.mp ans
  dsimp only at ans
  split at ans <;> try contradiction
  rename_i op family
  obtain ⟨⟨r,res⟩,sel,e⟩ := Option.map_eq_some_iff.mp ans
  change res = t at e
  subst res
  have value : op.apply tys ws = some w := by
    unfold tableOperation at applied
    cases answer : op.apply tys ws with
    | none =>
      cases dom : op.domainAt tys ws <;> simp [family, numeric, answer, dom] at applied
      split at applied <;> contradiction
    | some v =>
      simp [family, numeric, answer] at applied
      rw [applied]
  have eval := selectedEval sel value
  by_cases eq : op = .eq ∨ op = .ne
  · have rows : op.rows = [rowEq] := by rcases eq with rfl | rfl <;> rfl
    have same := select_single rows sel
    subst r
    have rt := Values.admitsEq_rt (o := op) (Op.select?_some sel).2.2
    subst t
    obtain ⟨d,_,_,rfl⟩ := ScalarRow.eval_some eval
    simp only [rowEq]
    split <;> exact truthFits inv _
  · obtain ⟨ne,nn⟩ := not_or.mp eq
    simp only [Bool.or_eq_true, beq_iff_eq, ite_eq_right eq] at sel
    obtain ⟨types,rt⟩ := select_types sel ne nn
    obtain ⟨count,ops⟩ := toBase inv types fit
    rw [rowFits inv rt]
    exact result_fits [] sel count ops eval

section
variable (g : Given) (program : SourceProgram)
local notation "b" => builtOf g program
local notation "o" => outerOf b
local notation "p" => rowInputs b o (selectedOf b)
local notation "I" => chapterInput b o p
local notation "sp" => stateParams b o p I
local notation "σ" => ChapterInput.chapterSetting I

/-- The span comparison is static. The result guarantee covers every
tuple of values of the operand types, including values absent in a run. -/
theorem TypesRead.rows_built
    (same : ((b).source.fns.all fun f => (typedExprs f).all (agrees b o p I (scalarLookup I) f)) = true) :
    ∀ f ∈ (b).source.fns, ∀ x ∈ typedExprs f, ∀ (r : String) (args : List Tree) (ty : MT)
      (ts : List MT) (ws : List Owned) (w : Owned),
    rowApplied p (b).source x.2 = some (r,args) → (sp).exprTy f x.1 x.2 = some ty →
    args.map (operandTy (sp) f x.1) = ts.map some → TypedAs σ ts ws →
    (σ).apply r ws = some w → (σ).typed w ty = true :=
  TypesRead.rows_of_lookup b o p I _ (scalarResults (programInventory g program)) same
end

end Kernel.ReadProgram.Laws
