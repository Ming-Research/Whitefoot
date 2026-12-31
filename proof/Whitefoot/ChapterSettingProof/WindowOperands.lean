module

public import Whitefoot.ChapterSettingProof.Stored
public import Whitefoot.ChapterSettingProof.WindowLayout
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.StateProof.JudgedViews

/-! # Retained operands and the content of a growing box -/

@[expose] public section


namespace Kernel.ChapterInput
open WinFacts StateProof.WindowChanges

variable {I : ChapterInput} {t u : Ty} {a w : Owned}

theorem operand_at {os : List (MT × Owned)} {ts : List Ty} {i : Nat} {ty : MT}
    (typed : os.all (fun x => I.typed x.2 x.1) = true)
    (types : os.mapM (fun x => MT.ownedTy? x.1) = some ts)
    (input : os[i]? = some (ty, a)) (ht : ts[i]? = some t) :
    ty = .owned t ∧ I.typed a (.owned t) = true ∧ (os.map (·.2))[i]? = some a := by
  obtain ⟨p, hp, eq⟩ := mapM_get types ht
  cases hp.symm.trans input
  cases ty with
  | owned v =>
    cases eq
    exact ⟨rfl, List.all_eq_true.mp typed _ (List.mem_of_getElem? input), by rw [List.getElem?_map, input]; rfl⟩
  | _ => cases eq

theorem box_inner (program : L3.ProgramInventory I.inv) (box : boxContent t = some u)
    {s : WinShape} (shape : shapeOf u = some s) :
    I.chapterSetting.field (.owned t) "inner" = some (0, .owned u) := by
  obtain ⟨own, decls⟩ := program
  have named : (I.inv.find? (.prelude "Box")).map (fun d => d.fields.map (·.name)) = some ["inner"] := by
    unfold Inventory.find?
    rw [decls]
    rfl
  cases hd : I.inv.find? (.prelude "Box") with
  | none => rw [hd] at named; cases named
  | some d =>
    rw [hd] at named
    have names : d.fields.map (·.name) = ["inner"] := Option.some.inj named
    unfold boxContent at box
    split at box
    · cases box
      rename_i fs
      change (I.inv.find? (.prelude "Box")).bind (fun decl =>
        (indexIn "inner" (decl.fields.map (·.name))).bind fun i =>
          (([u] : List Ty)[i]?).bind fun v => (partMode v).map fun m => (i, m)) = _
      rw [hd]
      simp only [Option.bind_some, names]
      have mode : partMode u = some (.owned u) := by
        unfold shapeOf at shape
        split at shape <;> first | rfl | cases shape
      change (partMode u).map (fun m => (0, m)) = _
      rw [mode]
      rfl
    · cases box

theorem box_typed (box : boxContent t = some u) (held : I.typed a (.owned t) = true)
    (inner : unbox a = some w) : I.typed w (.owned u) = true := by
  unfold unbox at inner
  split at inner
  · cases inner
    unfold boxContent at box
    split at box
    · cases box
      rename_i fs
      let b := Ty.named (.prelude "Box") [u] [] fs
      have elem : I.cells.elem b = none := rfl
      have vars : I.cells.variants b = [] := rfl
      have fields : I.cells.fields b = [u] := rfl
      have ks : I.cells.keySet b = false := rfl
      change fitsF I.cells ((rebox w).size + 1) b (rebox w) [] = true at held
      simp only [rebox, fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true,
        ↓reduceIte, elem, vars, fields, ks, Bool.false_and, Bool.and_eq_true] at held
      exact FitEdit.fits_fuel (tc := I.cells) (t := u) (v := w)
        ⟨(rebox w).size, (Bool.and_eq_true_iff.mp held.2).1⟩ (Nat.lt_succ_self _)
    · cases box
  · cases inner

end Kernel.ChapterInput
