module

public import Whitefoot.TypeProof.InputHeaders

/-! # What typing reads of a retained declaration (#1560)

`InputTyping.Reads` for a retained declaration's restricted and original
scopes, from the premises of `ModuleTypingSources`, given what its calls
read. A prelude signature is read in a scope of the empty program, whose
records declare nothing, so its types name no program declaration. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Domain Site Param)
open ModuleTables (Known)
open InputTyping (KnownMT Reads CallReads paramKnown paramMem formalMem)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Prelude signatures -/

theorem default_decls {f : FileId} {d : DeclView}
    (h : d ∈ ((default : Modules.Program).view f).decls) : False := by
  have e : ((default : Modules.Program).view f).decls = [] := rfl
  rw [e] at h
  cases h

theorem default_aliases {f : FileId} {a : Modules.AliasView}
    (h : a ∈ ((default : Modules.Program).view f).aliases) : False := by
  have e : ((default : Modules.Program).view f).aliases = [] := rfl
  rw [e] at h
  cases h

private theorem name_prel {k : ModId} {f : FileId} {dom : Domain} {s y : String} {d : DeclView}
    (h : Modules.resolveName pr (default : Modules.Program) k f dom s = some (.decl (.prel y) d)) :
    False := by
  unfold Modules.resolveName at h
  split at h
  · rename_i a ha
    exact default_aliases (List.mem_of_find?_eq_some ha)
  · split at h
    · cases h
    · split at h <;> cases h

/-- A lookup in a prelude signature's scope finds no declaration. -/
theorem prelude_decl {n : String} {sig : Modules.Sig} {u : NameUse} {r : DeclRef} {d : DeclView}
    {c : DeclClass} (h : lookup (preludeScope n sig) u = .ok (.target (.decl r d) c)) : False := by
  cases r with
  | decl k name =>
    obtain ⟨_, _, seen, _, _⟩ := lookup_located h (.inl rfl)
    rcases seen with ⟨_, vis⟩ | ⟨_, _, mem⟩
    · unfold Modules.visibleDecls at vis
      split at vis
      · exact default_decls vis
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp vis
        exact default_decls (decls_file (inventory_decls hx)).2
    · exact default_decls mem
  | prel y =>
    have hr := lookupExtendsResolve _ u _ _ h
    split at hr
    · obtain ⟨_, _, hp⟩ := hr
      unfold Modules.resolvePath at hp
      split at hp
      · obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
        exact name_prel hp
      · split at hp
        · split at hp
          · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hp
            cases e
          · contradiction
        · contradiction
    · rcases hr with ⟨_, _, hn⟩ | ⟨_, e⟩
      · exact name_prel hn
      · cases e

theorem prelude_group {n : String} {sig : Modules.Sig} {pt : Point} {site : Site} {q : Modules.Path}
    {g : GroupTarget} (h : groupTarget (preludeScope n sig) pt site q = some g) : False := by
  unfold groupTarget at h
  split at h
  · rename_i r d c hl
    exact prelude_decl hl
  · cases h

/-- A prelude signature's types name no program declaration. -/
theorem prelude_known {n : String} {sig : Modules.Sig} (x : Param) :
    KnownMT (key p m) (paramMT (preludeScope n sig) x) := by
  refine paramKnown (bang_known (key := key p m) (s := default) fun t ok => ?_)
  rw [← known_strip]
  have shape := elab_strip ok
  unfold shapeTy at shape
  split at shape <;> try contradiction
  rename_i ty he
  rw [← Except.ok.inj shape]
  simp only [shapeArgs] at he
  obtain ⟨⟨⟨xs, rest⟩, memo'⟩, hr, e⟩ := map_ok he
  cases e
  obtain ⟨ka, _, _⟩ := items_known (key := key p m) key_prelude (sc := preludeScope n sig)
    (Cov := fun _ => True) (pt := none) (site := default)
    (binding := fun r b =>
      bindingShapes (FullArguments.bound (preludeScope n sig).p) (preludeScope n sig) r b)
    (fun _ _ _ _ _ _ hl => (prelude_decl hl).elim)
    (fun _ _ _ _ _ hg _ _ _ _ _ => (prelude_group hg).elim)
    (x.ty.length + 1) false 1 x.ty (fun _ _ => trivial) [] (fun _ h => nomatch h) _ _ _ hr
  exact ka _ List.mem_cons_self

/-! ## The reads of a retained declaration -/

variable {u0 : Modules.BoundUnit}

/-- Every field of `Reads` but the calls follows from the premises. -/
theorem reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    (calls : ∀ j c, (j, c) ∈ d.writtenCalls →
      CallReads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
        (some j) c) :
    Reads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) where
  pr := rfl
  l3 := rfl
  m := rfl
  d := rfl
  std := stdRoot_read p m
  inv := agree T
  single := single_lookup L h
  params := params_eq C L E h
  constParamKnown := const_param_known C L h
  namedConst := fun u hu _ _ _ hl => named_const C L E hm h (single_covered f (p.view f) u hu) hl
  written := (E.scopes n f d h).2.2.1
  writtenKnown := fun _ _ _ hw _ ok => written_known C L h hw ok
  shapes := E.shapes n f d h
  suffixes := E.suffixes n f d h
  shapesKnown := fun _ _ _ hw _ ok => shape_known C L h hw ok
  header := fun _ hx => paramAt E h (paramMem (List.mem_append_left _ hx))
  headerKnown := fun _ hx => header_known C L h (List.mem_append_left _ hx)
  intros := intros_eq C L h
  formals := fun _ hg _ hs _ hx => paramAt E h (formalMem hg hs hx)
  formalsKnown := fun _ hg _ hs _ hx => formal_known C L h hg hs (List.mem_append_right _ hx)
  preludeKnown := fun _ _ _ x _ => prelude_known x
  ops := O.rows
  opsKnown := fun _ _ _ _ _ get args => opsKnown O get args
  calls := calls
  destrs := fun _ _ hs _ _ _ _ _ _ hk => destr_reads C L h hs hk

end Kernel.L3.ModuleInput
