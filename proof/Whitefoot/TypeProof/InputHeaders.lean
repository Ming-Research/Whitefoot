module

public import Whitefoot.TypeProof.InputGroups

/-! # Inventory reads in the restricted input (#1560)

A construction header and a named constant's type are read through a
search of a module's inventory. The restricted program's records are the
original's or absent, so its inventory's declarations of a kind other than
a function are original declarations. When the searched declaration is
visible in the retained interface, or the module is the target, TYPE-6's
uniqueness in the original inventory makes the two searches find the same
retained declaration. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW Site RecordView)
open ModuleTables (Known)
open InputInventory (known_unit)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## The class a lookup finds -/

/-- A declaration a lookup finds has the class it is found with. -/
theorem lookup_class {sc : NameScope} {u : NameUse} {r : DeclRef} {d : DeclView} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.decl r d) c)) : c ∈ kindClasses d.kind := by
  cases single : u.path.single? with
  | none =>
    unfold lookup at h
    simp only [single] at h
    split at h <;> cases h
    rename_i eq
    have mem : Found.target (.decl r d) c ∈ [Found.target (.decl r d) c] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨c', inside, e⟩ := List.mem_map.mp hc
    cases e
    exact (List.mem_filter.mp inside).1
  | some n =>
    cases hl : (u.domain == .label) with
    | false =>
      have alone := PartTypes.single_nonlabel hl single h
      have mem : Found.target (.decl r d) c ∈ sc.candidates u := by rw [alone]; simp
      simp only [NameScope.candidates, single] at mem
      obtain ⟨cand, _⟩ := List.mem_filter.mp mem
      rcases List.mem_append.mp cand with loc | mod
      · obtain ⟨_, _, e⟩ := List.mem_map.mp loc
        cases e
      · simp only [moduleCandidates] at mod
        have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
        rcases List.mem_append.mp orig with ts | ex
        · obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp ts
          obtain ⟨c', inside, e⟩ := List.mem_map.mp hc
          cases e
          exact (List.mem_filter.mp inside).1
        · split at ex <;> first
            | (obtain ⟨_, _, e⟩ := List.mem_map.mp ex; cases e)
            | cases ex
            | simp at ex
    | true =>
      unfold lookup at h
      simp only [single] at h
      split at h
      · split at h <;> (try split at h) <;> cases h
      · contradiction

theorem const_kind {k : Modules.DeclKind} (h : DeclClass.namedConst ∈ kindClasses k) : k = .constDecl := by
  cases k <;> simp [kindClasses] at h ⊢

/-! ## The restricted inventory's declarations -/

theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, w) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      have same : k = a := by simpa using e
      subst same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_some_mem h)

variable {u0 : Modules.BoundUnit}

/-- A declaration of a restricted record is one of the original record. -/
theorem view_sub (S : SourceFormat p) {f : FileId} {d : DeclView}
    (h : d ∈ ((read p m).program.view f).decls) : d ∈ (p.view f).decls := by
  unfold Modules.Program.view at h
  cases hl : (read p m).program.records.lookup f with
  | none =>
    rw [hl] at h
    cases h
  | some r =>
    rw [hl] at h
    have e : hit p f = some r := entries_hit p m (f, r) (lookup_some_mem hl)
    rw [hit_eq S] at e
    unfold Modules.Program.view
    rw [e]
    exact h

theorem decls_sub (S : SourceFormat p) {k : ModId} {x : FileId × DeclView}
    (h : x ∈ moduleDecls (read p m).program k) : x ∈ moduleDecls p k := by
  obtain ⟨g, d⟩ := x
  obtain ⟨hg, hd⟩ := decls_file h
  rw [(readData p m).recordsOfEq k] at hg
  exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨d, view_sub S hd, rfl⟩⟩

theorem inventory_of_decl {k : ModId} {x : FileId × DeclView} (h : x ∈ moduleDecls p k)
    (kind : x.2.kind ≠ .func) : x ∈ Modules.inventory p k := by
  have notFn : (x.2.kind != .func) = true := by
    cases hk : x.2.kind <;> first | exact absurd hk kind | decide
  simp only [Modules.inventory]
  refine List.mem_filter.mpr ⟨h, ?_⟩
  simp [notFn]

theorem inventory_sub (S : SourceFormat p) {k : ModId} {x : FileId × DeclView}
    (h : x ∈ Modules.inventory (read p m).program k) (kind : x.2.kind ≠ .func) :
    x ∈ Modules.inventory p k :=
  inventory_of_decl (decls_sub S (inventory_decls h)) kind

/-- A search of a checked module's inventory for declarations of one
name key and no function finds the same declaration in the restricted
inventory when each original declaration it may find is there. -/
theorem find_agree (C : Checked pr l3 p u0) {k : ModId} (hk : k ∈ p.unitModules)
    {P : FileId × DeclView → Bool} (nf : ∀ x, P x = true → x.2.kind ≠ .func)
    (same : ∀ x y, P x = true → P y = true → Names.key x.2 = Names.key y.2)
    (into : ∀ x ∈ Modules.inventory p k, P x = true → x ∈ Modules.inventory (read p m).program k) :
    (Modules.inventory (read p m).program k).find? P = (Modules.inventory p k).find? P := by
  cases hp : (Modules.inventory p k).find? P with
  | some x =>
    have hx := List.mem_of_find?_eq_some hp
    have px := List.find?_some hp
    cases hq : (Modules.inventory (read p m).program k).find? P with
    | none => exact absurd px (List.find?_eq_none.mp hq x (into x hx px))
    | some y =>
      have hy := List.mem_of_find?_eq_some hq
      have py := List.find?_some hq
      have yp := inventory_sub C.source hy (nf y py)
      rw [inventoryUnique C hk yp hx (same y x py px)]
  | none =>
    cases hq : (Modules.inventory (read p m).program k).find? P with
    | none => rfl
    | some y =>
      have hy := List.mem_of_find?_eq_some hq
      have py := List.find?_some hq
      exact absurd py (List.find?_eq_none.mp hp y (inventory_sub C.source hy (nf y py)))

/-- An inventory scope's search, in the restricted program and the
original, under `find_agree`'s conditions. -/
theorem scope_agree (C : Checked pr l3 p u0) {k : ModId} (hk : k ∈ p.unitModules) {nm : String}
    {accept : Modules.DeclKind → Bool} (nf : ∀ x, accept x = true → x ≠ .func)
    (same : ∀ x y, accept x = true → accept y = true →
      (x.domain == .typeName) = (y.domain == .typeName))
    (into : ∀ x ∈ Modules.inventory p k, (x.2.name == nm && accept x.2.kind) = true →
      x ∈ Modules.inventory (read p m).program k) :
    L3.inventoryScope pr l3 (read p m).program k nm accept =
      (L3.inventoryScope pr l3 p k nm accept).map
        (fun s => NameScope.of pr l3 (read p m).program s.m s.f s.d) := by
  have e := find_agree C hk (P := fun x => x.2.name == nm && accept x.2.kind)
    (fun x hx => nf _ (Bool.and_eq_true_iff.mp hx).2)
    (fun x y hx hy => by
      have nx : x.2.name = nm := eq_of_beq (Bool.and_eq_true_iff.mp hx).1
      have ny : y.2.name = nm := eq_of_beq (Bool.and_eq_true_iff.mp hy).1
      unfold Names.key
      rw [nx, ny, same _ _ (Bool.and_eq_true_iff.mp hx).2 (Bool.and_eq_true_iff.mp hy).2])
    into
  show ((Modules.inventory (read p m).program k).find? fun x => x.2.name == nm && accept x.2.kind).bind
      (fun x => some (NameScope.of pr l3 (read p m).program k x.1 x.2)) =
    Option.map (fun s => NameScope.of pr l3 (read p m).program s.m s.f s.d)
      (((Modules.inventory p k).find? fun x => x.2.name == nm && accept x.2.kind).bind
        (fun x => some (NameScope.of pr l3 p k x.1 x.2)))
  rw [e]
  cases ((Modules.inventory p k).find? fun x => x.2.name == nm && accept x.2.kind) <;> rfl

/-- What an inventory scope's search finds. -/
theorem scope_found {k : ModId} {nm : String} {accept : Modules.DeclKind → Bool} {s : NameScope}
    (h : L3.inventoryScope pr l3 p k nm accept = some s) :
    ∃ g d, s = NameScope.of pr l3 p k g d ∧ (g, d) ∈ Modules.inventory p k ∧ d.name = nm ∧
      accept d.kind = true := by
  change ((Modules.inventory p k).find? fun x => x.2.name == nm && accept x.2.kind).bind
      (fun x => some (NameScope.of pr l3 p k x.1 x.2)) = some s at h
  cases hf : (Modules.inventory p k).find? (fun x => x.2.name == nm && accept x.2.kind) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    cases h
    have test := List.find?_some hf
    have parts := Bool.and_eq_true_iff.mp test
    exact ⟨x.1, x.2, rfl, List.mem_of_find?_eq_some hf, eq_of_beq parts.1, parts.2⟩

/-! ## Construction headers -/

theorem nominal_accept {k : Modules.DeclKind} (h : (k == .struct || k == .enum) = true) :
    k = .struct ∨ k = .enum := by
  cases k <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)

theorem key_module (hm : m ∈ p.unitModules) (L : Lookups pr l3 p m) {k : ModId} {nm : String}
    (hk : key p m (.program k nm)) : k ∈ p.unitModules := by
  simp only [key] at hk
  rcases hk with e | ⟨hi, _⟩
  · exact e ▸ hm
  · exact (L.selected k hi).2

/-- A searched struct or enum of a module in `key` is in the restricted
inventory and retained. -/
theorem nominal_into (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {k : ModId} {nm : String}
    (hk : key p m (.program k nm)) {x : FileId × DeclView} (hx : x ∈ Modules.inventory p k)
    (named : x.2.name = nm) (kind : x.2.kind = .struct ∨ x.2.kind = .enum) :
    x ∈ Modules.inventory (read p m).program k ∧ retained p m k x.1 x.2 := by
  simp only [key] at hk
  rcases hk with e | ⟨hi, vis⟩
  · subst e
    exact ⟨by rw [ownInventory C.source]; exact hx, Or.inl ⟨rfl, inventory_decls hx⟩⟩
  · have hint := vis x.1 x.2 (inventory_decls hx) named kind
    refine ⟨?_, Or.inr ⟨hi, hint⟩⟩
    have hq : x ∈ interfaceDecls (read p m).program k := (L.foreign k hi).2 ▸ hint
    exact interface_inventory hq

theorem header_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {k : ModId} {nm : String} (hk : key p m (.program k nm))
    (n : ModId) (f : FileId) (d : DeclView) :
    L3.constructionHeader (NameScope.of pr l3 (read p m).program n f d) (.program k nm) =
      L3.constructionHeader (NameScope.of pr l3 p n f d) (.program k nm) := by
  have scope := scope_agree (nm := nm) (accept := fun k => k == .struct || k == .enum) C
    (key_module hm L hk)
    (fun x hx e => by rcases nominal_accept hx with h | h <;> rw [h] at e <;> cases e)
    (fun x y hx hy => by
      rcases nominal_accept hx with h | h <;> rcases nominal_accept hy with h' | h' <;>
        rw [h, h'] <;> rfl)
    (fun x hx t => (nominal_into C L hk hx (eq_of_beq (Bool.and_eq_true_iff.mp t).1)
      (nominal_accept (Bool.and_eq_true_iff.mp t).2)).1)
  show (L3.inventoryScope pr l3 (read p m).program k nm (fun k => k == .struct || k == .enum)).map _ =
    (L3.inventoryScope pr l3 p k nm (fun k => k == .struct || k == .enum)).map _
  rw [scope, Option.map_map]
  cases hs : L3.inventoryScope pr l3 p k nm (fun k => k == .struct || k == .enum) with
  | none => rfl
  | some s =>
    obtain ⟨g, d', rfl, hd, named, kind⟩ := scope_found hs
    have hret := (nominal_into C L hk hd named (nominal_accept kind)).2
    have kinds : L3.header (NameScope.of pr l3 (read p m).program k g d') =
        L3.header (NameScope.of pr l3 p k g d') := by
      rw [header_eq, header_eq]
      exact congrArg (List.map kindOf) (params_eq C L E hret)
    exact congrArg (fun ks => some (ConstructionHeader.mk (!d'.header.generics.isEmpty) ks)) kinds

/-! ## Named constants -/

theorem const_accept {k : Modules.DeclKind} (h : (k == .constDecl) = true) : k = .constDecl := by
  cases k <;> first | rfl | exact absurd h (by decide)

theorem bang_nil (sc : NameScope) (pt : Point) : elabTy! sc pt [] = .unit := by
  unfold elabTy!
  rw [elab_nil]

theorem const_mem {d : DeclView} (h : d.constTy.isEmpty = false) :
    (none, d.constTy, d.site) ∈ rawItems d := by
  apply InputTyping.writtenMem
  unfold Modules.DeclView.writtenTypes
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact List.mem_cons_self

/-- A retained const's declared type reads the same in both programs and is known. -/
theorem const_ty (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {k : ModId} {g : FileId} {d : DeclView} (hret : retained p m k g d) :
    declaredTy (NameScope.of pr l3 (read p m).program k g d) d.constTy =
      declaredTy (NameScope.of pr l3 p k g d) d.constTy ∧
    Known (key p m) (elabTy! (NameScope.of pr l3 p k g d) none d.constTy) := by
  cases he : d.constTy.isEmpty with
  | true =>
    have nil : d.constTy = [] := List.isEmpty_iff.mp he
    rw [nil, bang_nil]
    refine ⟨?_, known_unit⟩
    unfold declaredTy
    rw [elab_nil, elab_nil]
  | false =>
    have mem := const_mem he
    exact ⟨declared_eq ((E.scopes k g d hret).2.2.1 none d.constTy d.site mem), bang_written C L hret mem⟩

/-- The scope a named constant's declared type is read in, for a constant that a
covered use of a retained declaration finds: missing in both programs, or that
of one retained declaration. -/
theorem const_scope (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    {u : NameUse} (cov : SourceRecord.roleCovered f (p.view f) u = true) {mm : ModId} {nn : String}
    {dv : DeclView} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl mm nn) dv) .namedConst)) :
    (constantScope (NameScope.of pr l3 (read p m).program n f d) mm nn = none ∧
      constantScope (NameScope.of pr l3 p n f d) mm nn = none) ∨
    ∃ g d', retained p m mm g d' ∧
      constantScope (NameScope.of pr l3 (read p m).program n f d) mm nn =
        some (NameScope.of pr l3 (read p m).program mm g d') ∧
      constantScope (NameScope.of pr l3 p n f d) mm nn = some (NameScope.of pr l3 p mm g d') := by
  obtain ⟨named, _, place⟩ := found_retained C L h cov hl rfl
  have kind : dv.kind = .constDecl := const_kind (lookup_class hl)
  have dkey : Names.key dv = (nn, false) := by
    unfold Names.key
    rw [named, kind]
    rfl
  have keyOf : ∀ x : FileId × DeclView, (x.2.name == nn && x.2.kind == .constDecl) = true →
      Names.key x.2 = (nn, false) := by
    intro x hx
    have parts := Bool.and_eq_true_iff.mp hx
    unfold Names.key
    rw [eq_of_beq parts.1, const_accept parts.2]
    rfl
  -- Each searched const is the found one, which is retained and in the restricted inventory.
  have found : ∀ x ∈ Modules.inventory p mm, (x.2.name == nn && x.2.kind == .constDecl) = true →
      x ∈ Modules.inventory (read p m).program mm ∧ retained p m mm x.1 x.2 := by
    intro x hx t
    rcases place with ⟨e, g, hg⟩ | ⟨_, hi, g, hg⟩
    · subst e
      exact ⟨by rw [ownInventory C.source]; exact hx, Or.inl ⟨rfl, inventory_decls hx⟩⟩
    · have hmm : mm ∈ p.unitModules := (L.selected mm hi).2
      have same : x = (g, dv) :=
        inventoryUnique C hmm hx (interface_inventory hg) ((keyOf x t).trans dkey.symm)
      subst same
      have hq : (g, dv) ∈ interfaceDecls (read p m).program mm := (L.foreign mm hi).2 ▸ hg
      exact ⟨interface_inventory hq, Or.inr ⟨hi, hg⟩⟩
  have hmm : mm ∈ p.unitModules := by
    rcases place with ⟨e, _⟩ | ⟨_, hi, _⟩
    · exact e ▸ hm
    · exact (L.selected mm hi).2
  have scope := scope_agree (nm := nn) (accept := (· == .constDecl)) C hmm
    (fun x hx e => by rw [const_accept hx] at e; cases e)
    (fun x y hx hy => by rw [const_accept hx, const_accept hy])
    (fun x hx t => (found x hx t).1)
  unfold constantScope
  show (L3.inventoryScope pr l3 (read p m).program mm nn (· == .constDecl) = none ∧
      L3.inventoryScope pr l3 p mm nn (· == .constDecl) = none) ∨
    ∃ g d', retained p m mm g d' ∧
      L3.inventoryScope pr l3 (read p m).program mm nn (· == .constDecl) =
        some (NameScope.of pr l3 (read p m).program mm g d') ∧
      L3.inventoryScope pr l3 p mm nn (· == .constDecl) = some (NameScope.of pr l3 p mm g d')
  rw [scope]
  cases hs : L3.inventoryScope pr l3 p mm nn (· == .constDecl) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some s =>
    obtain ⟨g, d', rfl, hd, named', kind'⟩ := scope_found hs
    exact .inr ⟨g, d',
      (found (g, d') hd (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr named', kind'⟩)).2, rfl, rfl⟩

/-- A named constant that a covered use of a retained declaration finds
has one declared type in both programs, and it is known. -/
theorem named_const (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    {u : NameUse} (cov : SourceRecord.roleCovered f (p.view f) u = true) {mm : ModId} {nn : String}
    {dv : DeclView} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl mm nn) dv) .namedConst)) :
    namedConstTy (NameScope.of pr l3 (read p m).program n f d) mm nn =
      namedConstTy (NameScope.of pr l3 p n f d) mm nn ∧
    ∀ t, namedConstTy (NameScope.of pr l3 p n f d) mm nn = some t → Known (key p m) t := by
  unfold namedConstTy
  rcases const_scope C L hm h cov hl with ⟨a, b⟩ | ⟨g, d', hret, a, b⟩
  · rw [a, b]
    exact ⟨rfl, fun t ht => by cases ht⟩
  · rw [a, b]
    obtain ⟨same, known⟩ := const_ty C L E hret
    refine ⟨same, fun t ht => ?_⟩
    rw [declaredTy_some (show declaredTy (NameScope.of pr l3 p mm g d') d'.constTy = some t from ht)] at known
    exact known

/-- The type CONST-1 compares a named constant at is the same in both programs. -/
theorem named_const_type (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    {u : NameUse} (cov : SourceRecord.roleCovered f (p.view f) u = true) {mm : ModId} {nn : String}
    {dv : DeclView} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl mm nn) dv) .namedConst)) :
    (constantScope (NameScope.of pr l3 (read p m).program n f d) mm nn).map
        (fun source => elabTy! source none source.d.constTy) =
      (constantScope (NameScope.of pr l3 p n f d) mm nn).map
        (fun source => elabTy! source none source.d.constTy) := by
  rcases const_scope C L hm h cov hl with ⟨a, b⟩ | ⟨g, d', hret, a, b⟩
  · rw [a, b]
  · rw [a, b]
    refine congrArg some ?_
    show elabTy! (NameScope.of pr l3 (read p m).program mm g d') none d'.constTy =
      elabTy! (NameScope.of pr l3 p mm g d') none d'.constTy
    rw [elabTy!_declared, elabTy!_declared, (const_ty C L E hret).1]

end Kernel.L3.ModuleInput
