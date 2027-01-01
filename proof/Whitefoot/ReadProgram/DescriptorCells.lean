module

public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.StatePlacesProof

/-! # Agreement of the place reader with the descriptor of the storage type -/

@[expose] public section


namespace Kernel.ReadProgram

local instance descriptorTyEq : DecidableEq Ty := Ty.decEq

def ownerIs (actual : Option MT) (t : Ty) : Bool :=
  decide (actual = some (MT.owned t))

/-- Check the owner type itself. This also compares the two subscript
functions, without testing them at a finite sample of offsets. -/
def descriptorRead (sel : Selected) (prm : RowParams) (src : Source) (I : ChapterInput)
    (sp : SourceStateParams I.chapterSetting) (f : SourceFn) (x : SPos × Tree) : Bool :=
  match borrowedOutright x.2 with
  | none => true
  | some p =>
    match descriptorBorrow? (prm.storage src) p with
    | none => true
    | some d =>
      (sel.storageType d.base).any fun t =>
        ownerIs (sp.exprTy f x.1 (placeExpr d.base)) t &&
        (d.selector != .segment || (p.kids.getLast?.bind (prm.subscript src)).isNone) &&
        p.kids.getLast?.all fun s => (prm.key src s).isNone && (prm.measure src s).isNone

def descriptorsRead (b : Built) (o : Outer) (sel : Selected) : Bool :=
  let prm := rowInputs b o sel
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  b.source.fns.all fun f => (typedExprs f).all (descriptorRead sel prm b.source I sp f)

theorem descriptorsRead_sound {b : Built} {o : Outer} {sel : Selected} (ok : descriptorsRead b o sel = true) :
    let prm := rowInputs b o sel
    DescriptorCellsRead b.source prm (stateParams b o prm (chapterInput b o prm)) := by
  intro prm f hf x hx p d borrow desc
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok f hf) x hx
  unfold descriptorRead at h
  rw [borrow] at h
  dsimp only at h
  rw [desc] at h
  simp only [ownerIs,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,base,⟨ty,plain⟩,last⟩ := h
  refine ⟨MT.owned t,(chapterInput b o prm).cells.overModes,ty,rfl,?_,?_,?_⟩
  · change (sel.storageType d.base).map b.relationInput.cells.selectorCells =
      some (b.relationInput.cells.selectorCells t)
    rw [base]
    rfl
  · intro segment
    simpa [segment] using plain
  · intro s at_
    rw [at_] at last
    obtain ⟨key,measure⟩ := Bool.and_eq_true_iff.1
      (show ((prm.key b.source s).isNone && (prm.measure b.source s).isNone) = true from last)
    exact ⟨Option.isNone_iff_eq_none.1 key,Option.isNone_iff_eq_none.1 measure⟩

end Kernel.ReadProgram
