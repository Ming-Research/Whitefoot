module

public import Whitefoot.TypeProof.InputDeclState

/-! # The declaration reports and CONST-2 of a module's input (#1560)

`ModuleDeclarationReports` states the parts of `ModuleInput.Typing` that
the walk does not give at once: each declaration's argument and const slot
reports, its TYPE-9 questions with their placement verdict, and CONST-2.
The two programs' reads it needs are those of `retained_reads`, and the
typing states those of `typeDeclEq`.

`moduleDeclarationReports_of` composes it from three statements with its
premises: `ModuleArgumentReports` (the argument reports), `ModuleConstantReports`
(the const slot reports and CONST-2) and `ModulePlacementReports` (the TYPE-9
questions and their placement verdict). `moduleTypingSources_of` composes it
with the signatures and typing states proved in `InputDeclState` into
`ModuleTypingSources`. What each statement's proof reads beyond the premises,
and the lemma that closes each read, is listed in
`research/investigations/spec-redesign/LEAN-L3.md` under the restricted
input's declaration reports. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)

/-- The reports of one declaration that `declarationReads` compares after
its typing state. -/
def declarationChecks (a b : NameScope) (ia ib : Inventory) : Prop :=
  let x := typeDeclState a ia
  let y := typeDeclState b ib
  argumentReports a ia x.1.staged = argumentReports b ib y.1.staged ∧
  (a.d.constSlots a).flatMap ConstSlot.faults = (b.d.constSlots b).flatMap ConstSlot.faults ∧
  type9Questions a x.2 = type9Questions b y.2 ∧
  (placementReports ia (type9Questions a x.2) = [] →
    placementReports ib (type9Questions b y.2) = [])

/-- The declaration reports of the module's declarations, and CONST-2. -/
structure TypingReports (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    Prop where
  declarations : ∀ f d, (f, d) ∈ moduleDecls p m →
    let i := read p m
    declarationChecks (NameScope.of pr l3 i.program m f d) (NameScope.of pr l3 p m f d)
      (i.inventory pr l3) (Inventory.ofProgram pr l3 p)
  constants : ((read p m).checks pr l3).constants = [] → (original pr l3 p m).constants = []

/-- The argument reports of each declaration of the module, for every
typed list: `argumentReports` only prepends the typed list and filters it
by `constResolution`'s payloads, so the typing state is not read. -/
def ArgumentReportsAgree (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    Prop :=
  ∀ f d, (f, d) ∈ moduleDecls p m → ∀ s : List Staged,
    let i := read p m
    argumentReports (NameScope.of pr l3 i.program m f d) (i.inventory pr l3) s =
      argumentReports (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p) s

/-- The const slot reports of each declaration of the module, and CONST-2. -/
structure ConstantReportsAgree (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (m : ModId) : Prop where
  slots : ∀ f d, (f, d) ∈ moduleDecls p m →
    let a := NameScope.of pr l3 (read p m).program m f d
    let b := NameScope.of pr l3 p m f d
    (a.d.constSlots a).flatMap ConstSlot.faults = (b.d.constSlots b).flatMap ConstSlot.faults
  constants : ((read p m).checks pr l3).constants = [] → (original pr l3 p m).constants = []

/-- The TYPE-9 questions of each declaration of the module at its final
typing context, and their placement verdict. -/
def PlacementReportsAgree (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    Prop :=
  ∀ f d, (f, d) ∈ moduleDecls p m →
    let i := read p m
    let a := NameScope.of pr l3 i.program m f d
    let b := NameScope.of pr l3 p m f d
    let x := typeDeclState a (i.inventory pr l3)
    let y := typeDeclState b (Inventory.ofProgram pr l3 p)
    type9Questions a x.2 = type9Questions b y.2 ∧
    (placementReports (i.inventory pr l3) (type9Questions a x.2) = [] →
      placementReports (Inventory.ofProgram pr l3 p) (type9Questions b y.2) = [])

/-- The reports `moduleChecks` gives one declaration of its module. -/
def declReports (a : NameScope) (d : DeclView) (inv : Inventory) : List Staged :=
  argumentReports a inv (typeDeclState a inv).1.staged ++ (d.constSlots a).flatMap ConstSlot.faults ++
    ((placementReports inv (type9Questions a (typeDeclState a inv).2)).map
      fun r => (Modules.Stage.semantic, r)) ++ constParamFaults a

theorem perDecl_eq (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (m : ModId)
    (inv : Inventory) (nominals : List (ModId × FileId × DeclView)) (order : FileId → Nat) :
    (moduleChecks pr l3 q m inv nominals order).perDecl =
      (moduleDecls q m).flatMap fun x => declReports (NameScope.of pr l3 q m x.1 x.2) x.2 inv := by
  unfold moduleChecks declReports
  simp only [← declarationPlacements]
  generalize moduleDecls q m = ds
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    all_goals rfl

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- The restricted input reads each const parameter's type as the original
program does. -/
private theorem paramFaults_eq (E : Expansions pr l3 p m) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ moduleDecls p m) :
    constParamFaults (NameScope.of pr l3 (read p m).program m f d) =
      constParamFaults (NameScope.of pr l3 p m f d) := by
  unfold constParamFaults
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun g mem => ?_)
  obtain ⟨hg, hk⟩ := List.mem_filter.mp mem
  have same : elabTy (NameScope.of pr l3 (read p m).program m f d) none d.site g.ty =
      elabTy (NameScope.of pr l3 p m f d) none d.site g.ty :=
    (E.scopes m f d (own_retained hd)).2.2.1 none g.ty d.site (InputTyping.constGenericMem hg hk)
  dsimp only [NameScope.of] at same ⊢
  rw [same]

/-- A module input with no per-declaration report leaves none in the
original program. -/
theorem perDecl_of (L : Lookups pr l3 p m) (E : Expansions pr l3 p m) (R : TypingReports pr l3 p m) :
    ((read p m).checks pr l3).perDecl = [] → (original pr l3 p m).perDecl = [] := by
  intro h
  have hr : ((read p m).checks pr l3).perDecl =
      (moduleChecks pr l3 (read p m).program m ((read p m).inventory pr l3) (read p m).nominals
        (read p m).order).perDecl := rfl
  rw [hr, perDecl_eq, L.own, List.flatMap_eq_nil_iff] at h
  rw [original, perDecl_eq, List.flatMap_eq_nil_iff]
  intro x hx
  have hx' := h x hx
  obtain ⟨f, d⟩ := x
  obtain ⟨e1, e2, -, e4⟩ := R.declarations f d hx
  simp only [declReports, List.append_eq_nil_iff, List.map_eq_nil_iff] at hx' ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx'
  exact ⟨⟨⟨e1.symm.trans h1, e2.symm.trans h2⟩, e4 h3⟩, (paramFaults_eq E hx).symm.trans h4⟩

end Kernel.L3.ModuleInput

namespace Kernel

open L3.ModuleInput (Checked Lookups Expansions Tables Environments Operations TypingReports
  ArgumentReportsAgree ConstantReportsAgree PlacementReportsAgree)

/-- The declaration reports and CONST-2 of a module's input carry to the
original program, on the premises of `ModuleTypingSources`. -/
def ModuleDeclarationReports : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m →
    Environments pr l3 p m → Operations pr l3 p m → TypingReports pr l3 p m

/-- The argument reports of a module's input equal the original program's,
on the premises of `ModuleDeclarationReports`. -/
def ModuleArgumentReports : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m →
    Environments pr l3 p m → Operations pr l3 p m → ArgumentReportsAgree pr l3 p m

/-- The const slot reports of a module's input equal the original
program's, and its CONST-2 passing carries to the original program, on the
premises of `ModuleDeclarationReports`. -/
def ModuleConstantReports : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m →
    Environments pr l3 p m → Operations pr l3 p m → ConstantReportsAgree pr l3 p m

/-- The TYPE-9 questions of a module's input equal the original program's,
and its placement passing carries to the original program, on the premises
of `ModuleDeclarationReports`. -/
def ModulePlacementReports : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m →
    Environments pr l3 p m → Operations pr l3 p m → PlacementReportsAgree pr l3 p m

/-- The three statements give every declaration report and CONST-2: the
argument reports at the typed list both programs' typing ends with. -/
theorem moduleDeclarationReports_of (args : ModuleArgumentReports) (consts : ModuleConstantReports)
    (places : ModulePlacementReports) : ModuleDeclarationReports := by
  intro pr l3 p u C m hm L E T V O
  have A := args pr l3 p u C m hm L E T V O
  have K := consts pr l3 p u C m hm L E T V O
  have P := places pr l3 p u C m hm L E T V O
  refine ⟨fun f d hd => ?_, K.constants⟩
  unfold L3.ModuleInput.declarationChecks
  dsimp only
  obtain ⟨s1, -, -⟩ := L3.ModuleInput.state_eq C L E T O hm hd
  have q := P f d hd
  dsimp only at q
  refine ⟨?_, K.slots f d hd, q.1, q.2⟩
  rw [s1]
  exact A f d hd _

theorem moduleTypingSources_of (reports : ModuleDeclarationReports) : ModuleTypingSources := by
  intro pr l3 p u C m hm L E T V O
  have R := reports pr l3 p u C m hm L E T V O
  refine ⟨?_, ?_, L3.ModuleInput.perDecl_of L E R, R.constants⟩
  · intro n f d h _
    dsimp only
    intro σ ρ φ
    exact L3.ModuleInput.signatures_eq E h _ _ σ ρ φ
  · intro f d hd
    obtain ⟨s1, s2, s3⟩ := L3.ModuleInput.state_eq C L E T O hm hd
    exact ⟨s1, s2, s3, R.declarations f d hd⟩

end Kernel
