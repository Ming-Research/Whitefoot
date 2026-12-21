import Whitefoot.TypeProof.InputDeclState

/-! # The argument reports of a module's input (#1660): shared reads

`argumentReports` appends ten readers to the typed list. This file holds
what several of them read: the premises of one module, the scopes a found
declaration is read in, and the two readers that look names up alone
(`constResolution`, `groupFaults`). The other readers are in
`InputArgumentApplications`, `InputArgumentBindings`,
`InputArgumentRaw` and `InputArgumentTypes`; `InputArgumentReports.lean`'s
successor `InputArgumentCompose` joins them. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site ConstW)
open InputInventory (flatMap_congr')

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

/-- The scope a found declaration is read in is, in each program, the scope
of one retained declaration; or it has no record in either. -/
theorem Prem.scope_twin (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) {r : DeclRef} {d' : DeclView}
    {cls : DeclClass}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls)) :
    (scopeOf (NameScope.of pr l3 (read p m).program n f d) r d' = none ∧
      scopeOf (NameScope.of pr l3 p n f d) r d' = none) ∨
    ∃ n' f', retained p m n' f' d' ∧
      scopeOf (NameScope.of pr l3 (read p m).program n f d) r d' =
        some (NameScope.of pr l3 (read p m).program n' f' d') ∧
      scopeOf (NameScope.of pr l3 p n f d) r d' = some (NameScope.of pr l3 p n' f' d') := by
  obtain ⟨eq, ret⟩ := P.L.targets n f d h u cov r d' cls hl
  cases hs : declSource p r d' with
  | none =>
    left
    refine ⟨?_, ?_⟩
    · simp [scopeOf, NameScope.of, eq, hs]
    · simp [scopeOf, NameScope.of, hs]
  | some x =>
    right
    obtain ⟨n', f'⟩ := x
    refine ⟨n', f', ret n' f' hs, ?_, ?_⟩
    · simp [scopeOf, NameScope.of, eq, hs]
    · simp [scopeOf, NameScope.of, hs]

theorem app_eq {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) : a ++ b = c ++ d := by
  subst h1
  subst h2
  rfl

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
  refine flatMap_congr' fun x _ => ?_
  obtain ⟨root, pt, w, s⟩ := x
  refine flatMap_congr' fun y _ => ?_
  obtain ⟨i, tok⟩ := y
  cases tok with
  | const c =>
    dsimp only
    refine flatMap_congr' fun u hu => ?_
    exact lookupFault_eq (P.lookup_eq h (single_covered f _ u (constUses_single _ _ _ u hu)))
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
  have hd := (decls_file (retained_decls h)).2
  show groupFaults (NameScope.of pr l3 (read p m).program n f d) d =
    groupFaults (NameScope.of pr l3 p n f d) d
  unfold groupFaults
  dsimp only
  refine app_eq (app_eq ?_ rfl) rfl
  refine flatMap_congr' fun g hg => ?_
  refine app_eq ?_ ?_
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
