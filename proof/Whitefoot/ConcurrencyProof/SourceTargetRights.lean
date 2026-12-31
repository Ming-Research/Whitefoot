module

public import Whitefoot.ConcurrencyProof.SourceTargets
public import Whitefoot.ConcurrencyProof.CellTargetAccess

/-! # Rights at the launch that selected each binding [WAIT-2]

Only a mark may start without a value. Its root must still be live.
An old value need not equal the mark constant.
-/

@[expose] public section


namespace Kernel.CellTargetAccess

open Varied

variable {c : Started SiteCode} {env : Env} {last : Machine SourcePt}
  {b : MemberSite SourcePt} {Q : Type} {V : Views Q} {den : Denotes Q}

theorem operationRead (typed : SourceDomains.OperandsTyped c env last)
    (occ : b.Occurs c env last) {x : CellPart} (part : x.In b.cells)
    {e op} (fam : x.family = .op e op) :
    ∃ v, b.store.get? (b.starter.reached x.cell) = some (.owned v) ∧ sourceDomain x v := by
  obtain ⟨past, found, mode, idle, ⟨fs, frames⟩, ⟨es, row⟩, _, step, path⟩ := occ
  have through : PassesThrough c env last b.before :=
    ⟨past, .step _ _ _ (.strand b.starter.id) step path⟩
  have lawful := SourceDomains.lawfulIn typed _ _ _ fs _ es _ _ _ x through
    (List.mem_of_find?_eq_some found) mode idle frames row part
  obtain ⟨_, _, _, _, _, whole, _⟩ := selected (code := c.code) row part
  have held := lawful.2.1.resolve_right (fun missing => missing.1 whole)
  rw [fam] at held
  cases get : b.store.get? (b.starter.reached x.cell) with
  | none => rw [get] at held; exact (held : False).elim
  | some w =>
    rw [get] at held
    cases w with
    | owned v => exact ⟨v, rfl, held⟩
    | _ => exact (held : False).elim

/-- Assemble the rights using only the site selected by this launch.
The saved argument, live absent binding and enclosing view are obligations
of the surrounding activation. -/
theorem targets (names : CopiesUnnamedIn c env last) (occ : b.Occurs c env last)
    (typed : SourceDomains.OperandsTyped c env last)
    (marks : ∀ x : CellPart, x.In b.cells → ∀ v, x.family = .mark v →
      ∃ ty, CellTy.Values ty v ∧
        (b.store.get? (b.starter.reached x.cell) = none ∨
         ∃ w, b.store.get? (b.starter.reached x.cell) = some (.owned w) ∧ CellTy.Values ty w))
    (saved : ∀ x : CellPart, x.In b.cells → ∀ home name, x.cell = .binding home name →
      home ≠ b.frame.act → ∃ arg, b.before.store.root? (.binding b.frame.act arg) =
        some (.ref (.binding home name) []))
    (live : ∀ x : CellPart, x.In b.cells → ∀ v, x.family = .mark v →
      b.store.get? (b.starter.reached x.cell) = none →
      b.store.rootExists (b.starter.reached x.cell).root = true)
    (outer : ∀ x : CellPart, x.In b.cells → ∀ a ∈ x.reductionAccesses b.starter.reach,
      EnclosingCover V den b.before b.frame.origin a) :
    b.Targets c env V den sourceDomain := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  have one := (SourceDomains.declarations (c := c) row).1
  refine (OneCell.targets one).mpr ⟨SourceDomains.distinct names occ, ?_⟩
  intro i cl at_
  have part := Cell.part_in at_ (one cl (List.mem_of_getElem? at_))
  constructor
  · cases fam : cl.family with
    | op => exact True.intro
    | mark v =>
      obtain ⟨ty, hv, previous⟩ := marks _ part v fam
      rw [sourceDomain_mark (x := cl.part i) fam hv]
      exact ⟨hv, previous⟩
  · obtain ⟨_, _, _, _, original, _⟩ := selected (code := c.code) row part
    have mem := List.mem_of_find?_eq_some occ.2.1
    have whole := SourceDomains.reached_path occ.1 mem (q := (cl.part i).cell)
      (by rw [original]; rfl)
    have same : b.store = b.before.store := by
      change execRow b.starter.reach (Code.rowAt c.code b.frame.point b.frame.act)
        b.before.store [] = _ at row
      obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := c.code) row
      rw [finish, execRow] at row
      exact (RowResult.ok.inj row).1.symm
    have absent := live _ part
    have read : ∀ e op, (cl.part i).family = .op e op →
        ∃ v, b.store.get? (b.starter.reached (cl.part i).cell) = some (.owned v) := by
      intro e op eq
      obtain ⟨v, get, _⟩ := operationRead typed occ part eq
      exact ⟨v, get⟩
    rw [same] at read absent ⊢
    intro a ha
    obtain ⟨near, defined⟩ := permissions occ.1 mem original whole
      (saved _ part _ _ original) absent read a ha
    exact ⟨near, defined, outer _ part a ha⟩

#print axioms operationRead
#print axioms targets

end Kernel.CellTargetAccess
