import Whitefoot.TypeProof.InputDeclState
import Whitefoot.TypeProof.ExpansionReads

/-! # The argument reports of a module's input (#1660): shared reads

`argumentReports` appends ten readers to the typed list. This file holds the
premises of one module (`Prem`) and the two readers that look names up alone,
`constResolution` and `groupFaults`. The others are in

* `InputArgumentBindings`: `bindingFaults`;
* `InputArgumentApplications`: `applicationFaults` and
  `applicationBoundFaults`, over the covered roots of `InputArgumentRoots`;
* `InputArgumentEntries`: `entryArgumentFaults`;
* `InputArgumentTypes`: `initializerArgumentFaults` and `writtenType8Faults`;
* `InputArgumentRefine`: `entryFaults` and `rawArgsOf`.

`InputArgumentCompose` joins the ten. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site ConstW)
open InputInventory (EntryChange.flatMap_agree)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- The premises `ModuleArgumentReports` is stated under. -/
structure Prem (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (u0 : Modules.BoundUnit) : Prop where
  C : Checked pr l3 p u0
  L : Lookups pr l3 p m
  E : Expansions pr l3 p m
  T : Tables pr l3 p m
  O : Operations l3
  hm : m ∈ p.unitModules

variable {u0 : Modules.BoundUnit}

/-- `Reads` of a retained declaration, from the premises. -/
theorem Prem.reads (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    InputTyping.Reads (key p m) (NameScope.of pr l3 (read p m).program n f d)
      (NameScope.of pr l3 p n f d) ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) :=
  retained_reads P.C P.L P.E P.T P.O P.hm h

/-! ## Lookups -/

theorem lookupFault_eq {a b : NameScope} {u : NameUse} (h : lookup a u = lookup b u) :
    lookupFault a u = lookupFault b u := by
  unfold lookupFault
  rw [h]

/-- A covered use of a retained declaration looks up alike in both programs. -/
theorem Prem.lookup_eq (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) :
    lookup (NameScope.of pr l3 (read p m).program n f d) u =
      lookup (NameScope.of pr l3 p n f d) u :=
  (P.L.names n f d h).2.2.2.2 u cov

/-! ## `constResolution` -/

theorem constUses_single (c : ConstW) (pt : Point) (sites : Modules.ArgumentSites) :
    ∀ u ∈ constUses c pt sites, u.path.single?.isSome = true := by
  intro u hu
  unfold constUses at hu
  simp only [List.mem_append, List.mem_flatMap] at hu
  rcases hu with hu | ⟨x, _, hu⟩
  · generalize c.left = t at hu
    cases t with
    | num n => simp at hu
    | name s =>
      simp only [List.mem_singleton] at hu
      subst hu
      rfl
  · generalize x.2.2 = t at hu
    cases t with
    | num n => simp at hu
    | name s =>
      simp only [List.mem_singleton] at hu
      subst hu
      rfl

theorem constResolution_eq (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    constResolution (NameScope.of pr l3 (read p m).program n f d) =
      constResolution (NameScope.of pr l3 p n f d) := by
  unfold constResolution
  dsimp only [NameScope.of]
  refine EntryChange.flatMap_agree fun x _ => ?_
  obtain ⟨root, pt, w, s⟩ := x
  refine EntryChange.flatMap_agree fun y _ => ?_
  obtain ⟨i, tok⟩ := y
  cases tok with
  | const c =>
    dsimp only
    refine EntryChange.flatMap_agree fun u hu => ?_
    exact lookupFault_eq (P.lookup_eq h (PartTypes.single_covered f _ u (constUses_single _ _ _ u hu)))
  | _ => rfl

/-! ## `groupFaults` -/

theorem groupInterface_eq (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) {g : Modules.Generic} (hg : g ∈ d.header.generics) :
    groupInterface (NameScope.of pr l3 (read p m).program n f d).pr
        (NameScope.of pr l3 (read p m).program n f d).p (NameScope.of pr l3 (read p m).program n f d).m
        (NameScope.of pr l3 (read p m).program n f d).f g =
      groupInterface (NameScope.of pr l3 p n f d).pr (NameScope.of pr l3 p n f d).p
        (NameScope.of pr l3 p n f d).m (NameScope.of pr l3 p n f d).f g := by
  show groupInterface pr (read p m).program n f g = groupInterface pr p n f g
  cases hq : g.group with
  | none => simp [groupInterface, hq]
  | some q =>
    simp only [groupInterface, hq]
    rw [(P.L.paths n f d h g hg q hq).1]

theorem groupFaults_eq (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    groupFaults (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 (read p m).program n f d).d =
      groupFaults (NameScope.of pr l3 p n f d) (NameScope.of pr l3 p n f d).d := by
  have hd := (mem_moduleDecls (retained_decl h)).2
  show groupFaults (NameScope.of pr l3 (read p m).program n f d) d =
    groupFaults (NameScope.of pr l3 p n f d) d
  unfold groupFaults
  dsimp only
  refine append_eq (append_eq ?_ rfl) rfl
  refine EntryChange.flatMap_agree fun g hg => ?_
  refine append_eq ?_ ?_
  · cases hb : g.bound with
    | none => rfl
    | some b =>
      dsimp only
      split
      · rfl
      · exact lookupFault_eq (single_lookup P.L h (boundUse b d.site) rfl)
  · cases hq : g.group with
    | none => rfl
    | some q =>
      dsimp only
      have cov : SourceRecord.roleCovered f (p.view f) (groupUse q none d.site) = true :=
        group_covered' P.C hd hg hq d.site
      have lf := lookupFault_eq (P.lookup_eq h cov)
      have gi := groupInterface_eq P h hg
      rw [lf, gi]

end Kernel.L3.ModuleInput
