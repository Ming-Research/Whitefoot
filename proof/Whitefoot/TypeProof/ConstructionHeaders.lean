module

public import Whitefoot.TypeProof.ApplicationConstructions
public import Whitefoot.TypeProof.ArgumentHeaders
public import Whitefoot.TypeProof.InputFound

/-! # Every construction names a type with a header

A construction whose type name is written alone resolves to a struct, to a
variant an alias names, or to a prelude constructor, each of a declared
type. One that writes a variant after the type name names an enum of the
inventory, since TYPE-5's condition 8 rejects any other. The interface
records are listed, so a type another module's interface declares belongs to
that module's records. -/

@[expose] public section


namespace Kernel.L3

open ApplicationReports
open Modules (CallW DeclView DeclRef)

variable {sc : NameScope} {id : DeclId}

/-! ## The prelude's rows -/

private theorem prelude_row {n : String} {d : Decl} (h : (n, d) ∈ Prelude.nominals) :
    (nominalHeader sc (.prelude n)).isSome = true := by
  obtain ⟨⟨i, dd⟩, hx, he⟩ := List.mem_filterMap.mp h
  cases i with
  | prelude k =>
    cases he
    simp only [nominalHeader, constructionHeader, Option.isSome_map]
    exact find_of_mem (List.mem_append_left _ (List.mem_append_left _ hx)) rfl
  | host | program => cases he

private theorem owner_row {n : String} {e : DeclId} {d : Decl}
    (h : Prelude.variantOwner n = some (e, d)) : (nominalHeader sc e).isSome = true := by
  obtain ⟨k, found, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  obtain ⟨⟨o, dd⟩, hn, hk⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  exact prelude_row hn

private theorem constructor_row {pr : Modules.Params} {l3 : L3Params} {n : String}
    (h : DeclClass.structCtor ∈ prelClasses pr l3 n) : (nominalHeader sc (.prelude n)).isSome = true := by
  unfold prelClasses at h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp left
    repeat' split at hx
    all_goals cases hx
  · obtain ⟨⟨x, c⟩, hx, he⟩ := List.mem_map.mp right
    dsimp only at he
    subst he
    obtain ⟨extra, test⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨⟨rfl, _⟩, _⟩ := test
    unfold L3Params.prelExtra at extra
    rcases List.mem_append.mp extra with nominal | bound
    · obtain ⟨⟨o, d⟩, hn, hd⟩ := List.mem_flatMap.mp nominal
      dsimp only at hd
      split at hd
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hd)
        exact prelude_row hn
      · obtain ⟨_, _, e⟩ := List.mem_map.mp hd
        cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.mp bound
      cases e

/-! ## A type name written alone -/

/-- A constructor lookup's target has the class it was found with. -/
private theorem constructor_source {u : NameUse} {t : Modules.Target} {c : DeclClass}
    (dom : u.domain = .constructor) (h : lookup sc u = .ok (.target t c)) :
    c ∈ targetClasses sc.pr sc.l3 t ∧ c ∈ u.admits := by
  cases hs : u.path.single? with
  | none =>
    unfold lookup at h
    simp only [hs, dom, NameDomain.moduleDomains] at h
    split at h <;> cases h
    rename_i eq
    have here : Found.target t c ∈ [Found.target t c] := List.mem_cons_self
    rw [← eq] at here
    obtain ⟨t', _, h⟩ := List.mem_flatMap.mp here
    obtain ⟨c', hc, e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
    exact ⟨h1, by simpa using h2⟩
  | some n =>
    have mem : Found.target t c ∈ sc.candidates u := by
      rw [PartTypes.single_nonlabel (by rw [dom]; rfl) hs h]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hs, dom] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    refine ⟨?_, by simpa [Found.cls] using adm⟩
    rcases List.mem_append.mp cand with loc | mod
    · obtain ⟨_, _, e⟩ := List.mem_map.mp loc
      cases e
    · simp only [moduleCandidates, NameDomain.moduleDomains] at mod
      have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
      rcases List.mem_append.mp orig with direct | extra
      · obtain ⟨t', _, h⟩ := List.mem_flatMap.mp direct
        obtain ⟨c', hc, e⟩ := List.mem_map.mp h
        cases e
        exact (List.mem_filter.mp hc).1
      · obtain ⟨⟨x, c'⟩, hx, e⟩ := List.mem_map.mp extra
        cases e
        obtain ⟨listed, test⟩ := List.mem_filter.mp hx
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        change c' ∈ prelClasses sc.pr sc.l3 x
        unfold prelClasses
        refine List.mem_append_right _ (List.mem_map.mpr ⟨(x, c'), List.mem_filter.mpr ⟨listed, ?_⟩, rfl⟩)
        simp only [test.1.2, test.2, beq_self_eq_true, Bool.true_or, Bool.and_true]

private theorem decl_located {u : NameUse} {r : DeclRef} {d : DeclView} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.decl r d) c)) : Resolution.Located sc.p sc.m sc.f r d := by
  have hr := lookupExtendsResolve sc u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    exact Resolution.path_located hp
  · rcases hr with ⟨_, _, hn⟩ | ⟨_, e⟩
    · exact Resolution.name_located hn
    · cases e

private theorem enum_of {k : Modules.DeclKind} (h : (k != .enum) = false) : k = .enum := by
  cases k <;> first | rfl | cases h

private theorem nominal_of {k : Modules.DeclKind} (h : (k == .struct || k == .enum) = true) :
    k = .struct ∨ k = .enum := by
  cases k <;> first | exact .inl rfl | exact .inr rfl | cases h

private theorem variant_name {pr : Modules.Params} {p : Modules.Program} {m : Modules.ModId}
    {f : Modules.FileId} {dom : Modules.Domain} {x v : String} {r : DeclRef} {d : DeclView}
    (h : Modules.resolveName pr p m f dom x = some (.variant r d v)) :
    (∃ k name, r = .decl k name) ∧ d.kind = .enum := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      simp only [Modules.aliasTarget] at ht
      repeat' split at ht
      all_goals cases ht
      all_goals exact ⟨⟨_, _, rfl⟩, enum_of (by simp_all)⟩
    · contradiction
  · split at h
    · cases h
    · split at h <;> cases h

/-- A lookup finds a variant only of an enum, through an alias. -/
private theorem variant_enum {u : NameUse} {r : DeclRef} {d : DeclView} {v : String} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.variant r d v) c)) :
    (∃ k name, r = .decl k name) ∧ d.kind = .enum := by
  have hr := lookupExtendsResolve sc u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    unfold Modules.resolvePath at hp
    split at hp
    · obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact variant_name hp
    · split at hp
      · split at hp
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hp
          cases e
        · contradiction
      · contradiction
  · rcases hr with ⟨_, _, hn⟩ | ⟨_, e⟩
    · exact variant_name hn
    · cases e

private theorem ctor_struct (k : Modules.DeclKind) (c : DeclClass) (hc : c ∈ kindClasses k)
    (ad : c ∈ [DeclClass.structCtor, .enumVariant]) : k = .struct ∨ k = .enum := by
  cases k <;> cases c <;> simp_all [kindClasses]

private theorem alone_header (filed : sc.f ∈ sc.p.recordsOf sc.m) (interfaces : InterfacesRecorded sc.p)
    {q : Modules.Path} {pt : Point} {s : Modules.Site} {v : Option String}
    (h : typeCallee sc pt q none s = .ok (some (.construct id v))) :
    (nominalHeader sc id).isSome = true := by
  unfold typeCallee at h
  cases get : lookup sc (typeCalleeUse q pt none s) with
  | error miss => rw [get] at h; cases h
  | ok x =>
    rw [get] at h
    cases x with
    | «local» l => cases h
    | target t c =>
      obtain ⟨cls, adm⟩ := constructor_source rfl get
      have ad : c ∈ [DeclClass.structCtor, .enumVariant] := adm
      cases t with
      | module n => cases cls
      | decl r d =>
        cases h
        obtain ⟨n, rfl, loc⟩ := decl_located get
        obtain ⟨g, hg, hd⟩ := seen_file filed interfaces
          (loc.imp_right fun ⟨reg, _, _, mem⟩ => ⟨reg, mem⟩)
        exact declared_header hg hd (ctor_struct d.kind c cls ad)
      | variant r d w =>
        obtain rfl := List.mem_singleton.mp cls
        cases h
        obtain ⟨⟨k, name, rfl⟩, kind⟩ := variant_enum get
        obtain ⟨_, _, seen, named, _⟩ := ModuleInput.lookup_located get (.inr ⟨w, rfl⟩)
        subst named
        obtain ⟨g, hg, hd⟩ := seen_file filed interfaces
          (seen.imp_right fun ⟨_, reg, mem⟩ => ⟨reg, mem⟩)
        exact declared_header hg hd (.inr kind)
      | prelude n dom =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ad
        rcases ad with rfl | rfl
        · cases h
          exact constructor_row (pr := sc.pr) (l3 := sc.l3) cls
        · cases owner : Prelude.variantOwner n with
          | none => simp only [owner] at h; cases h
          | some x =>
            obtain ⟨e, d⟩ := x
            simp only [owner] at h
            cases h
            exact owner_row owner

/-! ## A variant written after the type name -/

private theorem fixed_not_program : (Prelude.decls ++ Host.decls).all (fun x =>
    match x.1 with
    | .program .. => false
    | _ => true) = true := by decide +kernel

/-- Every row of a program's inventory has a header. -/
private theorem row_header {d : Decl}
    (row : (Inventory.ofProgram sc.pr sc.l3 sc.p).find? id = some d) : (nominalHeader sc id).isSome = true := by
  unfold Inventory.find? at row
  obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp row
  have eq : x.1 = id := by simpa using List.find?_some hx
  subst eq
  have mem := List.mem_of_find?_eq_some hx
  unfold Inventory.ofProgram Inventory.ofNominals at mem
  rcases List.mem_append.mp mem with fixed | own
  · obtain ⟨i, dd⟩ := x
    cases i with
    | program m n =>
      have no := List.all_eq_true.mp fixed_not_program _ fixed
      cases no
    | prelude | host =>
      simp only [nominalHeader, constructionHeader, Option.isSome_map]
      exact find_of_mem (List.mem_append_left _ fixed) rfl
  · obtain ⟨⟨m, f, dd⟩, hn, he⟩ := List.mem_filterMap.mp own
    dsimp only at he
    split at he
    · rename_i ref
      cases he
      obtain ⟨_, _, listed⟩ := List.mem_flatMap.mp hn
      obtain ⟨_, hy, e⟩ := List.mem_map.mp listed
      cases e
      obtain ⟨src, kind⟩ := List.mem_filter.mp hy
      obtain ⟨hf, hd⟩ := ModuleInput.decls_file src
      have known := declared_header (sc := sc) hf hd (nominal_of kind)
      rw [ref] at known
      exact known
    · cases he

private theorem member_header {c : CallW} {v : String} (member : c.member = some v)
    (fault : variantFault (Inventory.ofProgram sc.pr sc.l3 sc.p) c id = none) :
    (nominalHeader sc id).isSome = true := by
  unfold variantFault at fault
  rw [member, Option.bind_some] at fault
  cases row : (Inventory.ofProgram sc.pr sc.l3 sc.p).find? id with
  | some d => exact row_header row
  | none =>
    cases id <;> simp [row] at fault

/-! ## Constructions -/

/-- A callee is a construction only through its type name. -/
private theorem construct_typed {cx : TCtx} {pt : Point} {c : CallW} {v : Option String}
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.construct id v)) :
    typeCallee cx.sc pt c.callee c.member c.site = .ok (some (.construct id v)) := by
  simp only [resolveCallee] at h
  split at h
  · cases get : typeCallee cx.sc pt c.callee c.member c.site with
    | error miss =>
      simp only [get] at h
      split at h <;> change none = some (CalleeIs.construct id v) at h <;> cases h
    | ok x =>
      simp only [get] at h
      change x = some (CalleeIs.construct id v) at h
      rw [h]
  · exfalso
    repeat' split at h
    all_goals first
      | (change none = some (CalleeIs.construct id v) at h; cases h)
      | (change some _ = some (CalleeIs.construct id v) at h; cases h)

theorem constructionKnown_of (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (interfaces : InterfacesRecorded sc.p) : ConstructionKnown sc := by
  rintro s id xs ⟨pt, c, calls, rfl, ⟨w, found⟩, _⟩
  obtain ⟨_, unit⟩ := v.selected
  cases member : c.member with
  | none =>
    have typed := construct_typed found
    rw [member] at typed
    exact alone_header unit.file interfaces typed
  | some x => exact member_header member (variant_declared (clean_of v pass) calls found)

end Kernel.L3

namespace Kernel

theorem constructionHeaders : ConstructionHeaders := by
  intro pr l3 p m hm _ f d hd pass interfaces
  exact L3.constructionKnown_of (L3.ApplicationReports.inRecord hm hd) pass interfaces

end Kernel
