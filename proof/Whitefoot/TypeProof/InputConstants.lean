import Whitefoot.TypeProof.InputDeclReports
import Whitefoot.TypeProof.InputNominals
import Whitefoot.TypeProof.ModuleEnvironments

/-! # CONST-2 on a module's restricted input (#1661)

The restricted program and the original give a module the same const
program: the same items, the lookups of their IDENTs, the consts of the
interfaces its lookups can find, and the same const items typing found
written. The two inventories agree at every type a const item names
(`InventoryAgreement`), so `judgeConst2` accepts in the original program
whenever it accepts in the restricted one. The module's CONST-2 report is
empty exactly when `judgeConst2` accepts. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open ModuleTables (Known)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

/-! ## The const program of a module -/

theorem constProgram_ext {a b : ConstProgram} (h1 : a.items = b.items) (h2 : a.resolved = b.resolved)
    (h3 : a.visible = b.visible) (h4 : a.hidden = b.hidden) (h5 : a.declared = b.declared)
    (h6 : a.writes = b.writes) : a = b := by
  cases a
  cases b
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem program_resolved (q : Modules.Program) (n : ModId) (decls : List (FileId × DeclView))
    (other : ModId → ConstEnv) :
    (constProgramWith pr l3 q n decls other).resolved =
      (identsFound pr l3 q n (constsOf decls)).filterMap fun (c, x, r) =>
        match r with
        | .ok _ => some (c, ((readsIn n (identsFound pr l3 q n (constsOf decls))).lookup (c, x)).getD x)
        | .error _ => none := rfl

theorem program_declared (q : Modules.Program) (n : ModId) (decls : List (FileId × DeclView))
    (other : ModId → ConstEnv) :
    (constProgramWith pr l3 q n decls other).declared =
      (identsFound pr l3 q n (constsOf decls)).flatMap fun (_, x, r) =>
        match r with
        | .error (.absent cs) => cs.map fun c => (x, c.text)
        | _ => [] := rfl

/-- A module's const program over kept declarations is the same in both
programs, the consts of other modules taken from environments that agree
on the modules its lookups can find. -/
theorem program_eq (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    {n : ModId} {decls : List (FileId × DeclView)} (ret : ∀ x ∈ decls, retained p m n x.1 x.2)
    {oQ oP : ModId → ConstEnv} (other : ∀ k, (k = m ∨ k ∈ (read p m).interfaces) → oQ k = oP k) :
    constProgramWith pr l3 (read p m).program n decls oQ = constProgramWith pr l3 p n decls oP := by
  obtain ⟨hi, hv⟩ := program_agree look fmt sp ret other
  have hF := found_agree look ret
  refine constProgram_ext hi ?_ hv rfl ?_ rfl
  · rw [program_resolved, program_resolved, hF]
  · rw [program_declared, program_declared, hF]

/-- The inventory of the module's own declarations is the same in both programs. -/
theorem inventory_eq (look : Lookups pr l3 p m) :
    Modules.inventory (read p m).program m = Modules.inventory p m := by
  unfold Modules.inventory
  rw [look.own, (readData p m).bundleModuleEq m]

/-- The interface consts both programs evaluate agree, at the depth each gives
the chain. -/
theorem env_depth (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
    (inv : InventoryAgreement pr l3 p m) :
    ∀ k, (k = m ∨ k ∈ (read p m).interfaces) →
      interfaceConstEnv pr l3 (read p m).program ((read p m).inventory pr l3)
          (interfaceDepth (read p m).program) k =
        interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p) k := by
  intro k hk
  rw [depthEq]
  exact env_agree look fmt sp inv _ k hk

/-- The const items of the module's own declarations name only `key` identities. -/
theorem own_items_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (other : ModId → ConstEnv) :
    ∀ c ∈ (constProgramWith pr l3 p m (Modules.inventory p m) other).items, Known (key p m) c.ty := by
  intro c hc
  simp only [constProgramWith] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨f, d⟩, hfd, e⟩ := List.mem_filterMap.mp hc0
  obtain ⟨⟨v, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp e
  have mem := (List.mem_filter.mp hfd).1
  exact (const_ty C L E (own_retained (inventory_decls mem))).2

/-! ## The first const without a value -/

/-- One const's fault at an environment. -/
def faultAt (inv : Inventory) (e : ConstEnv) (c : ConstItem) : Option (ConstItem × CFault) :=
  match evalCV inv e c.value c.ty with
  | .error f => some (c, f)
  | .ok _ => none

/-- The choice `firstFaultItem` makes among the consts without a value. -/
def pickFault (f : ConstEnv → ConstItem → Option (ConstItem × CFault)) (env typed : ConstEnv)
    (missing : List ConstItem) : Option (ConstItem × CFault) :=
  match (missing.filterMap (f typed)).head? with
  | some x => some x
  | none => missing.head?.bind (f env)

theorem firstFaultItem_eq (inv : Inventory) (env : ConstEnv) (items : List ConstItem) :
    firstFaultItem inv env items =
      pickFault (faultAt inv) env
        (env ++ (items.filter fun c => !env.any (·.1 == c.name)).map fun c => (c.name, c.ty, Owned.unit))
        (items.filter fun c => !env.any (·.1 == c.name)) := rfl

theorem pickFault_congr {f g : ConstEnv → ConstItem → Option (ConstItem × CFault)} {env typed : ConstEnv}
    {missing : List ConstItem} (h : ∀ e, ∀ c ∈ missing, f e c = g e c) :
    pickFault f env typed missing = pickFault g env typed missing := by
  unfold pickFault
  rw [filterMap_congr' (fun c hc => h typed c hc)]
  cases hh : (missing.filterMap (g typed)).head? with
  | some x => simp only [hh]
  | none =>
    simp only [hh]
    cases hm : missing.head? with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      exact h env c (List.mem_of_mem_head? (Option.mem_def.mpr hm))

theorem firstFaultItem_agree (h : InventoryAgreement pr l3 p m) (env : ConstEnv) (items : List ConstItem)
    (k : ∀ c ∈ items, Known (key p m) c.ty) :
    firstFaultItem ((read p m).inventory pr l3) env items =
      firstFaultItem (Inventory.ofProgram pr l3 p) env items := by
  rw [firstFaultItem_eq, firstFaultItem_eq]
  refine pickFault_congr fun e c hc => ?_
  simp only [faultAt, evalCV_agree h e c.value c.ty (k c (List.mem_filter.mp hc).1)]

/-! ## The verdict -/

/-- What an accepted const program has. -/
theorem accept_comps {inv : Inventory} {cp : ConstProgram} (acc : judgeConst2 inv cp = .accept) :
    unresolvedIdent cp = none ∧
    cp.items.find? (fun c => !decideConstAdmitted inv c.ty) = none ∧
    firstOnCycle cp.items = none ∧
    firstFault inv (evalConsts inv cp.visible cp.items) cp.items = none ∧ cp.writes = [] := by
  simp only [judgeConst2] at acc
  split at acc <;> try contradiction
  split at acc <;> try contradiction
  split at acc <;> try contradiction
  split at acc <;> try contradiction
  split at acc <;> try contradiction
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem accept_of_comps {inv : Inventory} {cp : ConstProgram} (h1 : unresolvedIdent cp = none)
    (h2 : cp.items.find? (fun c => !decideConstAdmitted inv c.ty) = none)
    (h3 : firstOnCycle cp.items = none)
    (h4 : firstFault inv (evalConsts inv cp.visible cp.items) cp.items = none) (h5 : cp.writes = []) :
    judgeConst2 inv cp = .accept := by
  simp only [judgeConst2, h1, h2, h3, h4, h5]

theorem constFollow_mem : constFollow ∈ InputInventory.follows := by
  unfold InputInventory.follows
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- CONST-2 accepts the const program in the original program's inventory
when it accepts it in the restricted one, for consts whose types are known. -/
theorem judge_agree (T : Tables pr l3 p m) (cp : ConstProgram) (k : ∀ c ∈ cp.items, Known (key p m) c.ty)
    (acc : judgeConst2 ((read p m).inventory pr l3) cp = .accept) :
    judgeConst2 (Inventory.ofProgram pr l3 p) cp = .accept := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := accept_comps acc
  refine accept_of_comps h1 ?_ h3 ?_ h5
  · have H : ∀ c ∈ cp.items, (!decideConstAdmitted ((read p m).inventory pr l3) c.ty) =
        (!decideConstAdmitted (Inventory.ofProgram pr l3 p) c.ty) := by
      intro c hc
      simp only [decideConstAdmitted,
        InputInventory.reaches_eq (agree T) (P := constFollow) constFollow_mem (k c hc)]
    have e := InputInventory.find?_congr' (l := cp.items)
      (p := fun c => !decideConstAdmitted ((read p m).inventory pr l3) c.ty)
      (q := fun c => !decideConstAdmitted (Inventory.ofProgram pr l3 p) c.ty) H
    exact e.symm.trans h2
  · have e : firstFault ((read p m).inventory pr l3) (evalConsts ((read p m).inventory pr l3) cp.visible cp.items)
        cp.items = firstFault (Inventory.ofProgram pr l3 p)
          (evalConsts (Inventory.ofProgram pr l3 p) cp.visible cp.items) cp.items := by
      unfold firstFault
      rw [consts_eq T.inventory (seed := cp.visible) k, firstFaultItem_agree T.inventory _ _ k]
    exact e.symm.trans h4

/-- The module's const program is the same in both programs, and CONST-2 accepts
it in the original whenever it accepts it in the restricted one. -/
theorem const2_transport (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (hm : m ∈ p.unitModules) (w : List (String × Modules.Site))
    (acc : judgeConst2 ((read p m).inventory pr l3)
      (constProgramOf pr l3 (read p m).program ((read p m).inventory pr l3) m w) = .accept) :
    judgeConst2 (Inventory.ofProgram pr l3 p)
      (constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) m w) = .accept := by
  have fmt := C.source
  have sp := supply C.source hm
  have ret : ∀ x ∈ Modules.inventory p m, retained p m m x.1 x.2 :=
    fun x hx => own_retained (inventory_decls hx)
  have hq := program_eq L fmt sp ret
    (oQ := interfaceConstEnv pr l3 (read p m).program ((read p m).inventory pr l3)
      (interfaceDepth (read p m).program))
    (oP := interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p))
    (env_depth L fmt sp T.inventory)
  have hcp : constProgramOf pr l3 (read p m).program ((read p m).inventory pr l3) m w =
      constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) m w := by
    unfold constProgramOf
    rw [inventory_eq L, hq]
  rw [hcp] at acc
  exact judge_agree T _ (fun c hc =>
    own_items_known C L E (interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p)) c hc) acc

/-! ## The const items typing found written -/

/-- The const items typing found written in the module's declarations, as
`moduleChecks` collects them. -/
def writtenIn (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (m : ModId) (inv : Inventory) :
    List (String × Modules.Site) :=
  let ds := moduleDecls q m
  let scopes := ds.map fun (f, d) => (NameScope.of pr l3 q m f d, d)
  let typedAll := scopes.map fun (sc, d) => (sc, d, typeDeclState sc inv)
  typedAll.flatMap fun (_, _, st, _) => st.constWrites

/-- The writes of two typing states agree declaration by declaration. The typing
states are free here: the proof never evaluates them. -/
theorem written_over {sa sb : FileId × DeclView → NameScope} {A B : NameScope → TState × TCtx}
    (ds : List (FileId × DeclView))
    (hd : ∀ x ∈ ds, (A (sa x)).1.constWrites = (B (sb x)).1.constWrites) :
    (((ds.map fun (f, d) => (sa (f, d), d)).map fun (sc, d) => (sc, d, A sc)).flatMap
        fun (_, _, st, _) => st.constWrites) =
      (((ds.map fun (f, d) => (sb (f, d), d)).map fun (sc, d) => (sc, d, B sc)).flatMap
        fun (_, _, st, _) => st.constWrites) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, d⟩ := x
    have h1 := hd (f, d) List.mem_cons_self
    have h2 := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.flatMap_cons]
    exact (congrArg (fun z => z ++ _) h1).trans (congrArg (fun z => _ ++ z) h2)

theorem writtenIn_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations l3) (hm : m ∈ p.unitModules) :
    writtenIn pr l3 (read p m).program m ((read p m).inventory pr l3) =
      writtenIn pr l3 p m (Inventory.ofProgram pr l3 p) := by
  unfold writtenIn
  dsimp only
  rw [L.own]
  refine written_over
    (sa := fun x => NameScope.of pr l3 (read p m).program m x.1 x.2)
    (sb := fun x => NameScope.of pr l3 p m x.1 x.2)
    (A := fun sc => typeDeclState sc ((read p m).inventory pr l3))
    (B := fun sc => typeDeclState sc (Inventory.ofProgram pr l3 p)) (moduleDecls p m) ?_
  intro x hx
  obtain ⟨f, d⟩ := x
  obtain ⟨s1, -, -⟩ := state_eq C L E T O hm hx
  exact congrArg TState.constWrites s1

/-- A module input with no CONST-2 report leaves none in the original program. -/
theorem constants_transport (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations l3) (hm : m ∈ p.unitModules) :
    ((read p m).checks pr l3).constants = [] → (original pr l3 p m).constants = [] := by
  intro h
  have hr : (moduleChecks pr l3 (read p m).program m ((read p m).inventory pr l3) (read p m).nominals
      (read p m).order).constants = [] := h
  simp only [moduleChecks] at hr
  split at hr <;> try contradiction
  rename_i no
  have accepted {inv : Inventory} {cp : ConstProgram}
      (h : ∀ r st s pl repair, judgeConst2 inv cp ≠ .reject r st s pl repair) :
      judgeConst2 inv cp = .accept := by
    cases eq : judgeConst2 inv cp with
    | accept => rfl
    | reject => exact (h _ _ _ _ _ eq).elim
  have acc := accepted no
  have acc' := const2_transport C L E T hm _ acc
  have hw := writtenIn_eq C L E T O hm
  have acc'' : judgeConst2 (Inventory.ofProgram pr l3 p)
      (constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) m
        (writtenIn pr l3 p m (Inventory.ofProgram pr l3 p))) = .accept := by
    rw [← hw]
    exact acc'
  simp only [original, moduleChecks]
  split
  · rename_i r st s pl repair hrej
    exact absurd (hrej.symm.trans acc'') (by intro e; cases e)
  · rfl

end Kernel.L3.ModuleInput
