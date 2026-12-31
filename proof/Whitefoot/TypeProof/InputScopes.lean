module

public import Whitefoot.TypeProof.InputElab
public import Whitefoot.TypeProof.BindingTable
public import Whitefoot.TypeProof.ElaboratedShapes

/-! # The scopes a retained declaration's lookups lead to (#1560)

A found declaration is read in the scope of the record `declSource`
gives. A module's interface record comes first among its records, so a
found interface declaration is read in its interface record, and the
scope is again a retained declaration's. Binding expansion follows such
scopes only, and so expands to known arguments. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open ModuleTables (Known)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## The record of a found declaration -/

theorem insertBy_mem {α : Type} {lt : α → α → Bool} {x y : α} {ys : List α}
    (h : y ∈ Modules.insertBy lt x ys) : y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simpa [Modules.insertBy] using h
  | cons z zs ih =>
    simp only [Modules.insertBy] at h
    split at h
    · rcases List.mem_cons.mp h with e | e
      · exact .inr (by rw [e]; exact List.mem_cons_self)
      · rcases ih e with e' | e'
        · exact .inl e'
        · exact .inr (List.mem_cons_of_mem _ e')
    · rcases List.mem_cons.mp h with e | e
      · exact .inl e
      · exact .inr e

theorem sortBy_mem {α : Type} {lt : α → α → Bool} {l : List α} {y : α}
    (h : y ∈ Modules.sortBy lt l) : y ∈ l := by
  induction l with
  | nil => simp [Modules.sortBy] at h
  | cons z zs ih =>
    simp only [Modules.sortBy, List.foldr_cons] at h
    rcases insertBy_mem h with e | e
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e)

/-- An interface record among a module's records is its first. -/
theorem first_interface {dir : Modules.DirId} {names : List String} {g : FileId}
    (hg : g ∈ (if names.contains "module.wfm" then [((dir, "module.wfm") : FileId)] else []) ++
      (Modules.sortBy (fun a b => decide (a < b)) (names.filter (·.endsWith ".wf"))).map (dir, ·))
    (hi : g.2 = "module.wfm") :
    g = (dir, "module.wfm") ∧ names.contains "module.wfm" = true := by
  rcases List.mem_append.mp hg with h | h
  · split at h
    · rename_i hc
      exact ⟨List.mem_singleton.mp h, hc⟩
    · simp at h
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    subst e
    simp only at hi
    subst hi
    have mem := (List.mem_filter.mp (sortBy_mem hx)).1
    exact ⟨rfl, by simpa using mem⟩

theorem interface_head {k : ModId} {g : FileId} (nb : p.isBundleModule k = false)
    (hg : g ∈ p.recordsOf k) (hi : Modules.isInterface g = true) :
    g = k.interfaceFile ∧ ∃ rest, p.recordsOf k = k.interfaceFile :: rest := by
  unfold Modules.Program.recordsOf at hg ⊢
  rw [ite_eq_right (show ¬(p.isBundleModule k = true) by simp [nb])] at hg ⊢
  have hi' : g.2 = "module.wfm" := eq_of_beq hi
  obtain ⟨e, hc⟩ := first_interface hg hi'
  refine ⟨e, ?_⟩
  dsimp only
  rw [ite_eq_left hc]
  exact ⟨_, rfl⟩

theorem source_of {k : ModId} {name : String} {d : DeclView} {g0 : FileId}
    (hg0 : g0 ∈ p.recordsOf k) (hd : d ∈ (p.view g0).decls) (named : d.name = name) :
    ∃ g, declSource p (.decl k name) d = some (k, g) ∧ g ∈ p.recordsOf k ∧ d ∈ (p.view g).decls ∧
      ((p.recordsOf k).head? = some g0 → g = g0) := by
  simp only [declSource]
  have sat : ((p.view g0).decls.any fun x => x.name == name && decide (x = d)) = true :=
    List.any_eq_true.mpr ⟨d, hd, by simp [named]⟩
  cases hf : (p.recordsOf k).find? (fun f => (p.view f).decls.any fun x => x.name == name && decide (x = d)) with
  | none => exact absurd sat (List.find?_eq_none.mp hf g0 hg0)
  | some g =>
    refine ⟨g, rfl, List.mem_of_find?_eq_some hf, ?_, ?_⟩
    · have test := List.find?_some hf
      obtain ⟨x, hx, e⟩ := List.any_eq_true.mp test
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      rw [← e.2]
      exact hx
    · intro head
      cases hl : p.recordsOf k with
      | nil => rw [hl] at head; cases head
      | cons a rest =>
        rw [hl] at head hf
        simp only [List.head?_cons, Option.some.injEq] at head
        subst head
        simp only [List.find?, sat, Option.some.injEq] at hf
        exact hf.symm

/-- A found declaration's scope is a retained declaration's. -/
theorem source_retained {k : ModId} {name : String}
    {d : DeclView} (named : d.name = name)
    (place : (k = m ∧ ∃ g, (g, d) ∈ moduleDecls p m) ∨
      (k ≠ m ∧ k ∈ (read p m).interfaces ∧ ∃ g, (g, d) ∈ interfaceDecls p k)) :
    ∃ g, declSource p (.decl k name) d = some (k, g) ∧ retained p m k g d := by
  rcases place with ⟨km, g0, h0⟩ | ⟨_, hk, g0, h0⟩
  · rw [← km] at h0
    obtain ⟨hg0, hd⟩ := decls_file h0
    obtain ⟨g, src, hg, hdg, _⟩ := source_of hg0 hd named
    refine ⟨g, src, .inl ⟨km, ?_⟩⟩
    rw [← km]
    exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨d, hdg, rfl⟩⟩
  · have inv := (List.mem_filter.mp h0)
    obtain ⟨hg0, hd⟩ := decls_file (inventory_decls inv.1)
    obtain ⟨g, src, hg, hdg, first⟩ := source_of hg0 hd named
    refine ⟨g, src, .inr ⟨hk, ?_⟩⟩
    cases hb : p.isBundleModule k with
    | true =>
      exact interface_of (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨d, hdg, rfl⟩⟩) (by simp [hb])
    | false =>
      have hi : Modules.isInterface g0 = true := by
        have pred : (Modules.isInterface g0 || p.isBundleModule k) = true := inv.2
        simpa [hb] using pred
      obtain ⟨e0, rest, hl⟩ := interface_head hb hg0 hi
      have e : g = g0 := first (by simp [hl, e0])
      rw [e]
      exact h0

/-! ## Good scopes -/

/-- The scope of a retained declaration. -/
def Good (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (sc : NameScope) : Prop :=
  ∃ n f d, retained p m n f d ∧ sc = NameScope.of pr l3 p n f d

theorem group_lookup {sc : NameScope} {pt : Point} {site : Site} {q : Modules.Path} {r : DeclRef}
    {b : DeclView} (h : groupTarget sc pt site q = some (.binding r b)) :
    ∃ c, lookup sc (groupUse q pt site) = .ok (.target (.decl r b) c) := by
  unfold groupTarget at h
  split at h
  · rename_i r0 d0 c0 hl
    split at h
    · cases h
      exact ⟨c0, hl⟩
    · split at h <;> cases h
  · cases h

theorem group_covered {f : FileId} {rv : Modules.RecordView} {q : Modules.Path} {pt : Point}
    {site : Site} :
    SourceRecord.roleCovered f rv (groupUse q pt site) =
      SourceRecord.roleCovered f rv (typeNameUse q none default) := rfl

/-- A covered binding group of a good scope is read in a good scope. -/
theorem bind_good {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {sc : NameScope} (G : Good pr l3 p m sc) {q : Modules.Path} {k : Nat}
    (cov : Covered sc (.name q k)) {pt : Point} {site : Site} {r : DeclRef} {b : DeclView}
    (h : groupTarget sc pt site q = some (.binding r b)) {src : NameScope}
    (hs : scopeOf sc r b = some src) : Good pr l3 p m src := by
  obtain ⟨n, f, d, hret, rfl⟩ := G
  obtain ⟨c, hl⟩ := group_lookup h
  cases r with
  | prel => cases hs
  | decl k' name =>
    have cov' : SourceRecord.roleCovered f (p.view f) (groupUse q pt site) = true := by
      rw [group_covered]
      exact cov
    obtain ⟨named, _, place⟩ := found_retained C L hret cov' hl rfl
    obtain ⟨g, src', hret'⟩ := source_retained named place
    simp only [scopeOf, NameScope.of] at hs
    rw [src'] at hs
    cases hs
    exact ⟨k', g, b, hret', rfl⟩

/-- A token stream its record covers has covered tokens in the scope of
any declaration of that record. -/
theorem tokens_covered {n : ModId} {f : FileId} {d : DeclView} {w : TyW}
    (hw : SourceRecord.tokensCovered f (p.view f) w = true) :
    ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok := by
  simp only [SourceRecord.tokensCovered, List.all_eq_true] at hw
  intro tok htok
  cases tok with
  | name q k => exact hw _ htok
  | _ => trivial

/-- A raw item of a declaration of the record has covered tokens. -/
theorem raw_covered (S : SourceFormat p) {n : ModId} {f : FileId} {d : DeclView}
    (hd : d ∈ (p.view f).decls) {pt : Point} {w : TyW} {s : Site} (hw : (pt, w, s) ∈ rawItems d) :
    ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok := by
  have all := S.paths f d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  exact tokens_covered (List.all_eq_true.mp all.1 (pt, w, s) hw)

theorem good_decl {sc : NameScope} (G : Good pr l3 p m sc) :
    sc.d ∈ (p.view sc.f).decls ∧ sc = NameScope.of pr l3 p sc.m sc.f sc.d := by
  obtain ⟨n, f, d, hret, rfl⟩ := G
  exact ⟨(decls_file (retained_decls hret)).2, rfl⟩

/-! ## Binding expansions -/

theorem step_known {K : DeclId → Prop} {read : NameScope → DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope}
    {r : DeclRef} {b : DeclView}
    (child : ∀ src, scopeOf sc r b = some src → ∀ q args, b.bindsTo = some (q, args) →
      ∀ memo, MemoOK K memo → ∀ xs tail memo',
        (shapeItems (read src) src none b.site true (args.flatten.length + 1) args.length args.flatten).run memo =
          .ok ((xs, tail), memo') →
        ArgsKnown K xs ∧ MemoOK K memo')
    {memo memo' : List (BindingKey × List TArg)} {xs : List TArg} (hm : MemoOK K memo)
    (ok : (bindingShapeStep read sc r b).run memo = .ok (xs, memo')) : ArgsKnown K xs ∧ MemoOK K memo' :=
  step_hold (P := Known K) child hm ok

/-- A binding read from good scopes expands to known arguments. -/
theorem binding_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    (prel : ∀ n, key p m (.prelude n)) :
    ∀ depth sc r b, (∀ src, scopeOf sc r b = some src → Good pr l3 p m src) →
      ∀ memo, MemoOK (key p m) memo → ∀ xs memo', (bindingShapes depth sc r b).run memo = .ok (xs, memo') →
        ArgsKnown (key p m) xs ∧ MemoOK (key p m) memo' :=
  binding_hold (Q := Known (key p m)) (G := Good pr l3 p m) (Cov := Covered)
    (fun src G => leaves_known prel fun q k cov r d c hl => by
      obtain ⟨n0, f0, d0, hret, rfl⟩ := G
      exact found_key C L hret (u := typeNameUse q none d0.site) cov rfl hl rfl)
    (fun src G _ _ cov _ _ hg _ hs => bind_good C L G cov hg hs)
    (fun src G q args bt tok htok => by
      obtain ⟨w, hw, ht⟩ := List.mem_flatten.mp htok
      obtain ⟨hd, hsc⟩ := good_decl G
      have raw : (none, w, src.d.site) ∈ rawItems src.d := by
        simp only [rawItems, nonInitializerItems, List.mem_append]
        refine .inl (.inr ?_)
        rw [bt]
        exact List.mem_map.mpr ⟨w, hw, rfl⟩
      rw [hsc]
      exact raw_covered C.source hd raw tok ht)

/-! ## Written types -/

/-- A type names the nominals its shape names. A function argument's own
types are no part of the type's row. -/
theorem known_strip {K : DeclId → Prop} (t : Ty) : Known K (strip t) ↔ Known K t := by
  induction t using tyInduction with
  | named d ts cs fs ih =>
    rw [strip_named, ModuleTables.known_named, ModuleTables.known_named]
    refine and_congr_right fun _ => ⟨fun h t ht => (ih t ht).mp (h _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), ?_⟩
    intro h u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact (ih t ht).mpr (h t ht)
  | run b t ih => rw [strip_run]; exact ih
  | _ => simp only [strip]

theorem key_prelude (n : String) : key p m (.prelude n) := trivial

theorem map_ok {α β ε : Type} {f : α → β} {x : Except ε α} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- Item elaboration of a covered stream in a retained declaration's
scope, from any known memo, gives known arguments and leaves the memo
known. -/
theorem covered_items_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {s : Site} :
    ∀ fuel inArgs k w, (∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) →
      ∀ memo, MemoOK (key p m) memo → ∀ xs rest memo',
        (shapeItems (fun r b => bindingShapes (FullArguments.bound p) (NameScope.of pr l3 p n f d) r b)
          (NameScope.of pr l3 p n f d) pt s inArgs fuel k w).run memo = .ok ((xs, rest), memo') →
        ArgsKnown (key p m) xs ∧ MemoOK (key p m) memo' := by
  intro fuel inArgs k w cov memo hm xs rest memo' run
  have G : Good pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  obtain ⟨ka, _, km⟩ := items_known (key := key p m) key_prelude (sc := NameScope.of pr l3 p n f d)
    (Cov := Covered (NameScope.of pr l3 p n f d))
    (pt := pt) (site := s)
    (binding := fun r b => bindingShapes (FullArguments.bound p) (NameScope.of pr l3 p n f d) r b)
    (fun q k cov r d' c hl => found_key C L h (u := typeNameUse q pt s) cov rfl hl rfl)
    (fun q k cov r b hg memo hm xs memo' run =>
      binding_known C L key_prelude _ _ r b (fun src hs => bind_good C L G cov hg hs) memo hm xs memo' run)
    fuel inArgs k w cov memo hm xs rest memo' run
  exact ⟨ka, km⟩

/-- A covered stream in a retained declaration's scope has a shape that
names only identities in `key`. -/
theorem covered_shape_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {w : TyW} {s : Site}
    (cov : ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) {t : Ty}
    (shape : shapeTy (NameScope.of pr l3 p n f d) pt s w = .ok t) : Known (key p m) t := by
  unfold shapeTy at shape
  split at shape <;> try contradiction
  rename_i ty he
  rw [← Except.ok.inj shape]
  simp only [shapeArgs] at he
  obtain ⟨⟨⟨xs, rest⟩, memo'⟩, hr, e⟩ := map_ok he
  cases e
  exact (covered_items_known C L h (w.length + 1) false 1 w cov [] (fun _ h => nomatch h) _ _ _ hr).1
    _ List.mem_cons_self

/-- Its type names only those too. -/
theorem covered_written_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {w : TyW} {s : Site}
    (cov : ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) {t : Ty}
    (ok : elabTy (NameScope.of pr l3 p n f d) pt s w = .ok t) : Known (key p m) t :=
  (known_strip t).mp (covered_shape_known C L h cov (elab_strip ok))

/-- The types a kept binding's interface application gives name only
identities in `key`. -/
theorem application_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {sc : NameScope} (G : Good pr l3 p m sc) {app : List XArg}
    (h : bindingApplication sc sc.d = some app) : ∀ t, XArg.ty t ∈ app → Known (key p m) t := by
  unfold bindingApplication at h
  obtain ⟨⟨target, ws⟩, written, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, read, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have cov : ∀ tok ∈ ws.flatten, Covered sc tok := by
    intro tok htok
    obtain ⟨w, hw, ht⟩ := List.mem_flatten.mp htok
    obtain ⟨hd, hsc⟩ := good_decl G
    have raw : (none, w, sc.d.site) ∈ rawItems sc.d := by
      simp only [rawItems, nonInitializerItems, List.mem_append]
      refine .inl (.inr ?_)
      rw [written]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    rw [hsc]
    exact raw_covered C.source hd raw tok ht
  have parse := (BindingProjection.parsed ((FullArguments.reads.exactly _ _ _ _ _).mp read)
    sc.d.site).run _ (Nat.lt_succ_self _) []
  have shapes := (items_known (key := key p m) key_prelude (sc := sc) (Cov := Covered sc)
    (fun q k cov r d' c hl => by
      obtain ⟨n0, f0, d0, hret, rfl⟩ := G
      exact found_key C L hret (u := typeNameUse q none d0.site) cov rfl hl rfl)
    (fun q k cov r b hg memo hm xs memo' run => by
      obtain ⟨hit, rfl⟩ := BindingProjection.read_ok.mp run
      obtain ⟨_, full⟩ := BindingProjection.binding_ok hit
      exact ⟨(binding_known C L key_prelude _ _ r b (fun src hs => bind_good C L G cov hg hs) []
        (fun _ h => nomatch h) _ _ full).1, hm⟩)
    _ _ _ _ cov [] (fun _ h => nomatch h) _ _ _ parse).1
  intro t ht
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp ht
  have part : typePart a = some t := by
    cases a with
    | fnParam | constant | function => simp [Argument.toXArg, typePart] at e
    | _ => simpa [Argument.toXArg, typePart] using e
  rw [← known_strip]
  refine filtered_known shapes _ (Eq.mp (congrArg (fun l => strip t ∈ l)
    (BindingProjection.projected_columns xs).1.symm) ?_)
  exact List.mem_map.mpr ⟨t, PartTypes.typeParts_mem ha part, rfl⟩

/-- The shape of a written type of a retained declaration names only
identities in `key`. -/
theorem shape_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {w : TyW} {s : Site}
    (hw : (pt, w, s) ∈ rawItems d) {t : Ty} (ok : shapeTy (NameScope.of pr l3 p n f d) pt s w = .ok t) :
    Known (key p m) t :=
  covered_shape_known C L h (raw_covered C.source (decls_file (retained_decls h)).2 hw) ok

/-- A written type of a retained declaration names only identities in `key`. -/
theorem written_known {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {pt : Point} {w : TyW} {s : Site}
    (hw : (pt, w, s) ∈ rawItems d) {t : Ty} (ok : elabTy (NameScope.of pr l3 p n f d) pt s w = .ok t) :
    Known (key p m) t :=
  covered_written_known C L h (raw_covered C.source (decls_file (retained_decls h)).2 hw) ok

end Kernel.L3.ModuleInput
