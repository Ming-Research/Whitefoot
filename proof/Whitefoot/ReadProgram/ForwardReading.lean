module

public import Whitefoot.ReadProgram.Admission
public import Whitefoot.ReadProgram.Functions
public import Whitefoot.ChapterSettingProof.Windows
public import Whitefoot.OpProof.Values

/-! # Reading both outcomes of an accepted propagation -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3
local instance forwardDecEq : DecidableEq Ty := Ty.decEq

structure ResultCells (I : ChapterInput) (t s e : Ty) : Prop where
  variants : I.variants (.owned t) = some ["Ok","Err"]
  success : partMode s = some (.owned s) → I.payloadField (.owned t) "Ok" "value" = some (0,.owned s)
  failure : partMode e = some (.owned e) → I.payloadField (.owned t) "Err" "error" = some (0,.owned e)
  payload : I.cells.variants t = [[s],[e]]
  ordinary : I.cells.elem t = none
  aggregate : I.cells.primitive t = false
  unshared : I.cells.handle t = false
  entry : (I.cells.entryView t).isNone = true
  node : ∀ ps, nodeFits I.cells t false 1 ps = true

private theorem resultCells {I : ChapterInput} {carried : Ty → String → Bool → List FootRead}
    {t s e : Ty} (inv : ProgramInventory I.inv)
    (read : (typeSys I.inv carried).resultParts t = some (s,e)) : ResultCells I t s e := by
  have read : (if L3.isResult t = true ∧ (rowOf I.inv t).parts = .payloadFieldsOwned then
        match payloadTypes I.inv t with
        | [[s], [e]] => some (s, e)
        | _ => none
      else none) = some (s,e) := read
  split at read <;> try contradiction
  rename_i h
  obtain ⟨name,parts⟩ := h
  split at read <;> try contradiction
  rename_i a b types
  cases read
  have tag : I.tagged (.owned t) =
      some [{ name := "Ok", fields := [{ name := "value", ty := Ty.param 0 }] },
        { name := "Err", fields := [{ name := "error", ty := Ty.param 1 }] }] := by
    unfold L3.isResult at name
    split at name <;> try contradiction
    rename_i n ts cs fs
    have eq : n = "Result" := eq_of_beq name
    subst n
    obtain ⟨ds,decls⟩ := inv
    unfold ChapterInput.tagged
    simp only [parts, beq_self_eq_true, ↓reduceIte,Inventory.find?,decls]
    rw [find?_append_of_some _ _ (find?_append_of_some _ _ Values.prelude_result)]
    rfl
  have cells : I.cells.variants t = [[s],[e]] := types
  have elem : I.cells.elem t = none := slotType_enum parts
  have value : I.cells.noValue t = false := by
    change rowNoValue I.inv t = false
    cases t <;> simp_all only [L3.isResult, Bool.false_eq_true, rowNoValue, beq_self_eq_true] <;> rfl
  have cell : I.cells.cell t = false := by
    change isCell I.inv t = false
    unfold isCell
    rw [parts]
    rfl
  have keySet : I.cells.keySet t = false := payload_not_keySet I.inv t parts
  have entry : (I.cells.entryView t).isNone = true := by
    change (if (rowOf I.inv t).parts == .entriesReached then slotType I.inv t else none).isNone = true
    rw [parts]
    rfl
  refine ⟨?_,?_,?_,cells,elem,?_,payload_no_handle parts,entry,
    fun ps => by simp [nodeFits, flagsFit, value, cell, keySet, elem, cells]⟩
  · unfold ChapterInput.variants
    rw [tag]; rfl
  · intro mode
    simp only [ChapterInput.payloadField]
    rw [tag]
    change (I.cells.variants t)[0]?.bind (fun us => us[0]?.bind fun u => (partMode u).map fun m => (0,m)) = _
    rw [cells]
    exact congrArg (Option.map fun m => (0,m)) mode
  · intro mode
    simp only [ChapterInput.payloadField]
    rw [tag]
    change (I.cells.variants t)[1]?.bind (fun us => us[0]?.bind fun u => (partMode u).map fun m => (0,m)) = _
    rw [cells]
    exact congrArg (Option.map fun m => (0,m)) mode
  · change rowPrimitive I.inv t = false
    cases t <;> simp_all only [L3.isResult, Bool.false_eq_true, rowPrimitive, beq_self_eq_true] <;> rfl

private theorem onePart {I : ChapterInput} {n : Nat} {u : Ty} {ps : Kernel.Parts}
    (fit : partsFitF (fitsF I.cells n) [] 0 [u] ps = true) :
    ∃ w, ps = .full w .nil ∧ partMode u = some (.owned u) ∧ fitsTy I.cells u w = true := by
  cases ps with
  | nil | vacant => cases fit
  | full w tail =>
    have rest := (Bool.and_eq_true_iff.mp fit).2
    cases tail <;> try contradiction
    have first : fitsF I.cells n u w [] = true := (Bool.and_eq_true_iff.mp fit).1
    have value : I.typed w (.owned u) = true := FitEdit.fits_fuel ⟨n,first⟩ (Nat.lt_succ_self _)
    have plain := ChapterInput.typed_no_run value
    exact ⟨w,rfl,(by cases u <;> first | rfl | cases plain),value⟩

/-- The error an accepted propagation forwards is a value of the enclosing
function's `Result`, as its payload fits the error type both share. -/
private theorem failureTyped {I : ChapterInput} {r z e : Ty} (ret : ResultCells I r z e) {y : Owned}
    (fit : fitsTy I.cells e y = true) : fitsTy I.cells r (.agg false 1 (Kernel.Parts.ofList [some y])) = true := by
  have no : ([] : List Path).contains [] = false := rfl
  have inner : fitsF I.cells (Owned.size (.agg false 1 (Kernel.Parts.ofList [some y]))) e y [] = true :=
    FitEdit.fits_fuel ⟨_,fit⟩ (by simp only [Kernel.Parts.ofList, Owned.size, Kernel.Parts.size]; omega)
  unfold fitsTy
  simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, ret.aggregate, ret.unshared, ret.entry, ret.node,
    ret.ordinary, ret.payload, Bool.not_false, Bool.true_and]
  change ((([] : List Path).contains [] || fitsF I.cells _ e y []) && true) = true
  rw [no, Bool.false_or, Bool.and_true]
  exact inner

private theorem decodeOutcomes {I : ChapterInput} {t s e r z : Ty} {w : Owned}
    (b : Built) (o : Outer) (sel : Selected)
    (a : ResultCells I t s e) (ret : ResultCells I r z e) (fit : I.typed w (.owned t) = true) :
    OutcomeRead I.chapterSetting (rowInputs b o sel) b.source (.owned t) (some (.owned r)) w := by
  have typed : fitsTy I.cells t w = true := fit
  rcases fits_cases typed with ⟨h,_⟩ | ⟨h,_⟩ | ⟨heap,k,ps,rfl,_,_,parts⟩
  · rw [a.aggregate] at h; cases h
  · rw [a.unshared] at h; cases h
  obtain ⟨rfl,fs,get,values⟩ := parts a.ordinary (by rw [a.payload]; simp)
  rw [a.payload] at get
  match k, get with
  | 0, get =>
    cases get
    obtain ⟨y,rfl,mode,_⟩ := onePart values
    exact ⟨_,0,_,a.variants,rfl,.inl ⟨rfl,0,y,congrArg (Option.map Prod.fst) (a.success mode),rfl,rfl⟩⟩
  | 1, get =>
    cases get
    obtain ⟨y,rfl,mode,held⟩ := onePart values
    refine ⟨_,1,_,a.variants,rfl,.inr ⟨rfl,0,y,.owned r,1,congrArg (Option.map Prod.fst) (a.failure mode),rfl,rfl,?_,
      congrArg (Option.map Prod.fst) (ret.failure mode),failureTyped ret held,rfl⟩⟩
    change (I.variants (.owned r)).bind _ = _
    rw [ret.variants]; rfl
  | k + 2, get => simp at get

variable (b : Built) (o : Outer) (sel : Selected) (I : ChapterInput)
local notation "prm" => rowInputs b o sel
local notation "sp" => stateParams b o prm I

/-- The link from the expanded statement to chapter nine's node, before
applying ERR-3. No result tag or payload type is assumed. -/
def PropagationNodes (calls : CallReading) : Prop :=
  ∀ f ∈ b.source.fns, ∀ x ∈ statementsOf f, ∀ e ty, propagated? x.2.stmt = some e →
    (sp).exprTy f x.1 e = some ty →
    ∃ fn body i mode t, calls.functions.fn? f.name = some fn ∧ fn.body = some body ∧
      body.node i = .propagate mode t ∧ ty = MT.owned t ∧
      ((sp).declared f.name).map (·.resultTy) = fn.boundary.results.head?.map MT.owned

theorem PlacesRead.outcomes (calls : CallReading) (carried : Ty → String → Bool → List FootRead)
    (inv : ProgramInventory I.inv)
    (ok : letI := L3.typeSys I.inv carried; Accepted calls.functions calls.nodeStates)
    (nodes : PropagationNodes b o sel I calls)
    (f : SourceFn) (hf : f ∈ b.source.fns) (x : SPos × Tree) (hx : x ∈ statementsOf f)
    (e : Tree) (ty : MT) (form : propagated? x.2.stmt = some e)
    (typed : (sp).exprTy f x.1 e = some ty) (w : Owned) (fit : I.typed w ty = true) :
    OutcomeRead I.chapterSetting prm b.source ty (((sp).declared f.name).map (·.resultTy)) w := by
  letI := L3.typeSys I.inv carried
  obtain ⟨fn,body,i,mode,t,found,read,node,rfl,decl⟩ := nodes f hf x hx e ty form typed
  have check := (CallProof.accepted_body ok found read).2 i
  rw [node] at check
  simp only [nodeCheck, Option.map_eq_none_iff] at check
  unfold err3Check at check
  dsimp only at check
  split at check
  · rename_i s er r parts results
    rw [decl, results]
    cases ret : TypeSys.resultParts r with
    | none => simp [ret] at check
    | some pair =>
      rcases pair with ⟨z,er'⟩
      have eq : er = er' := by simpa [ret] using check
      subst er'
      exact decodeOutcomes b o sel (resultCells (carried := carried) inv parts)
        (resultCells (carried := carried) inv ret) fit
  · contradiction

end Kernel.ReadProgram.Laws
