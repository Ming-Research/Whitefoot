module

public import Whitefoot.TypeProof.ArgumentKinds

/-! # Headers of the nominals a use holds

A type name's lookup finds a struct or enum of a module's records, or a
prelude or host type, so its identity has a header once every registered
module's interface record is listed. A construction's identity has one by
`ConstructionKnown`, which `ConstructionHeaders.lean` proves. Expansion reads
other scopes of the same program, whose headers are the same. -/

@[expose] public section


namespace Kernel.L3

open ApplicationReports
open Modules (Site TyW DeclRef DeclView)

/-- Every nominal of an argument has a header under `H`. -/
inductive Headed (H : DeclId → Option (List Kind)) : Argument → Prop where
  | typeParam (i) : Headed H (.typeParam i)
  | fnParam (i) : Headed H (.fnParam i)
  | constant (c) : Headed H (.constant c)
  | int (b s) : Headed H (.int b s)
  | float (b) : Headed H (.float b)
  | unit : Headed H .unit
  | nominal (d xs) : (H d).isSome = true → (∀ a ∈ xs, Headed H a) → Headed H (.nominal d xs)
  | function (r xs) : (∀ a ∈ xs, Headed H a) → Headed H (.function r xs)

section
variable {H : DeclId → Option (List Kind)} {a b : Argument}

theorem Headed.sub (ha : Headed H a) (h : Subterm a b) : Headed H b := by
  induction h with
  | self => exact ha
  | nominal d xs x a hx _ ih =>
    cases ha with
    | nominal _ _ _ all => exact ih (all x hx)
  | function r xs x a hx _ ih =>
    cases ha with
    | function _ _ all => exact ih (all x hx)
  | left _ _ _ _ _ ih => exact ih (.constant _)
  | right _ _ _ _ _ ih => exact ih (.constant _)

theorem Headed.header (ha : Headed H a) {id : DeclId} {xs : List Argument}
    (h : Subterm a (.nominal id xs)) : (H id).isSome = true := by
  cases ha.sub h with
  | nominal _ _ known _ => exact known

theorem headed_forwards (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    ∀ a ∈ forwards sc gi g, Headed H a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    split
    · exact .typeParam _
    · exact .constant _
  · obtain ⟨⟨i, n⟩, _, he⟩ := List.mem_filterMap.mp ha
    change (if n.startsWith s!"#{gi}." then some (Argument.fnParam i) else none) = some a at he
    split at he
    · cases he; exact .fnParam _
    · contradiction

theorem Headed.substitution {args : List Argument} (ha : Headed H a) (hs : ∀ x ∈ args, Headed H x)
    (h : substitute args a = some b) : Headed H b := by
  induction ha generalizing b with
  | typeParam i | fnParam i =>
    simp only [substitute, actual] at h
    exact hs _ (List.mem_filter.mp (List.mem_of_getElem? h)).1
  | constant c => simp only [substitute, Option.some.injEq] at h; subst b; exact .constant _
  | int _ _ | float _ | unit =>
    simp only [substitute, Option.some.injEq] at h
    subst b
    constructor
  | nominal d xs known _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .nominal _ _ known ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := subst_member he hy
    exact ih x hx eq
  | function r xs _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .function _ _ ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := subst_member he hy
    exact ih x hx eq

private theorem headed_atom {t : Ty} (hn : ∀ d ts cs fs, t ≠ .named d ts cs fs) (he : typePart a = some t) :
    Headed H a := by
  cases a <;> simp [typePart] at he
  case nominal d xs => exact False.elim (hn _ _ _ _ he.symm)
  all_goals constructor

end

/-! ## The declaration a type name finds -/

theorem find_of_mem {inv : Inventory} {id : DeclId} {x : DeclId × Decl}
    (mem : x ∈ inv.decls) (eq : x.1 = id) : (inv.find? id).isSome = true := by
  cases get : inv.find? id with
  | some _ => rfl
  | none =>
    unfold Inventory.find? at get
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp get) x mem
    simp [eq] at no

theorem nominal_kind (k : Modules.DeclKind) (c : DeclClass) (hc : c ∈ kindClasses k)
    (ad : c ∈ [DeclClass.genericType, .nominalType]) : k = .struct ∨ k = .enum := by
  cases k <;> cases c <;> simp_all [kindClasses]

private theorem prelude_listed {pr : Modules.Params} {l3 : L3Params} {name : String} {c : DeclClass}
    (run : name ≠ "Run") (hc : c ∈ prelClasses pr l3 name)
    (ad : c ∈ [DeclClass.genericType, .nominalType]) :
    Prelude.decls.any (·.1 == .prelude name) = true := by
  unfold prelClasses at hc
  rcases List.mem_append.mp hc with left | right
  · obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp left
    split at hx
    · split at hx
      · rename_i cond
        simpa [run] using cond
      · cases hx
    · cases hx; simp at ad
    · cases hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp right
    have dom := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at dom
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ad
    rcases ad with h | h <;> rw [h] at dom <;> simp [DeclClass.domain] at dom

/-- A struct or enum a module's record declares has a header under its
identity. -/
theorem declared_header {sc : NameScope} {n : Modules.ModId} {f : Modules.FileId} {dd : DeclView}
    (hf : f ∈ sc.p.recordsOf n) (hd : dd ∈ (sc.p.view f).decls) (kind : dd.kind = .struct ∨ dd.kind = .enum) :
    (nominalHeader sc (DeclId.ofRef sc.p.stdRoot (.decl n dd.name))).isSome = true := by
  have notFn : (dd.kind != .func) = true := by rcases kind with k | k <;> rw [k] <;> decide
  have nominal : (dd.kind == .struct || dd.kind == .enum) = true := by
    rcases kind with k | k <;> rw [k] <;> decide
  have mem : (f, dd) ∈ Modules.inventory sc.p n := by
    unfold Modules.inventory
    dsimp only
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨dd, hd, rfl⟩⟩, ?_⟩
    dsimp only
    rw [notFn]
    simp
  simp only [DeclId.ofRef]
  split
  · rename_i host
    obtain ⟨contains, _⟩ := Bool.and_eq_true_iff.mp host
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp contains)
    simp only [nominalHeader, constructionHeader, Option.isSome_map]
    exact find_of_mem (List.mem_append_left _ (List.mem_append_right _ hx)) eq
  · cases get : (Modules.inventory sc.p n).find? (fun x =>
        x.2.name == dd.name && (x.2.kind == .struct || x.2.kind == .enum)) with
    | none =>
      have no := List.find?_eq_none.mp get _ mem
      refine absurd ?_ no
      show (dd.name == dd.name && (dd.kind == .struct || dd.kind == .enum)) = true
      rw [nominal, Bool.and_true]
      exact beq_self_eq_true _
    | some entry => simp [nominalHeader, constructionHeader, inventoryScope, get]

/-- What a record sees in its own module, or a registered module's interface
record declares, is declared in a record of that module. -/
theorem seen_file {p : Modules.Program} {m n : Modules.ModId} {f : Modules.FileId} {dd : DeclView}
    (filed : f ∈ p.recordsOf m) (interfaces : InterfacesRecorded p)
    (seen : (n = m ∧ dd ∈ Modules.visibleDecls p m f) ∨
      (p.isRegistered n = true ∧ dd ∈ (p.view n.interfaceFile).decls)) :
    ∃ g ∈ p.recordsOf n, dd ∈ (p.view g).decls := by
  rcases seen with ⟨same, vis⟩ | ⟨reg, mem⟩
  · rw [same]
    exact Resolution.visible_record filed vis
  · refine ⟨_, ?_, mem⟩
    have listed := interfaces n
    have nonempty : (p.view n.interfaceFile).decls.isEmpty = false := by
      cases e : (p.view n.interfaceFile).decls with
      | nil => rw [e] at mem; cases mem
      | cons => rfl
    simpa [SourceRecord.interfaceRecorded, reg, nonempty] using listed

/-- The identity a type name elaborates to has a header. -/
theorem typeName_header {sc : NameScope} (filed : sc.f ∈ sc.p.recordsOf sc.m)
    (interfaces : InterfacesRecorded sc.p) {q : Modules.Path} {pt : Point} {s : Site}
    {found : Found} {args : List TArg} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (get : lookup sc (typeNameUse q pt s) = .ok found)
    (named : namedTy found args sc = .named id ts cs fs) :
    (nominalHeader sc id).isSome = true := by
  cases found with
  | «local» l => simp [namedTy] at named
  | target dst cls =>
    obtain ⟨res, inTarget, admitted⟩ := PartTypes.target_source (u := typeNameUse q pt s) rfl get
    have ad : cls ∈ [DeclClass.genericType, .nominalType] := admitted
    cases dst with
    | decl r dd =>
      have hid : id = DeclId.ofRef sc.p.stdRoot r := PartTypes.namedTy_target named
      have kind := nominal_kind dd.kind cls inTarget ad
      obtain ⟨n, hr, loc⟩ := Resolution.resolved_located (pr := sc.pr) (l3 := sc.l3) (d := sc.d) (q := q)
        (by exact res)
      subst hr
      obtain ⟨f, hf, hd⟩ := seen_file filed interfaces
        (loc.imp_right fun ⟨reg, _, _, mem⟩ => ⟨reg, mem⟩)
      rw [hid]
      exact declared_header hf hd kind
    | prelude name dom =>
      have hid : id = .prelude name := PartTypes.namedTy_target named
      by_cases run : name = "Run"
      · subst run
        simp [namedTy] at named
      · have listed := prelude_listed run inTarget ad
        obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp listed
        rw [hid]
        simp only [nominalHeader, constructionHeader, Option.isSome_map]
        exact find_of_mem (List.mem_append_left _ (List.mem_append_left _ hx)) (by simpa using eq)
    | module => simp [namedTy] at named
    | variant => simp [namedTy] at named

/-! ## Scopes expansion reads -/

theorem scope_same {sc src : NameScope} {r : DeclRef} {d : DeclView}
    (h : scopeOf sc r d = some src) :
    src.f ∈ src.p.recordsOf src.m ∧ nominalHeader src = nominalHeader sc ∧ src.p = sc.p := by
  obtain ⟨⟨n, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, rfl, rfl⟩
  cases r with
  | prel => simp [declSource] at found
  | decl m name =>
    simp only [declSource] at found
    obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact List.mem_of_find?_eq_some hg

theorem group_same {sc src : NameScope} {g : Modules.Generic} {r : DeclRef}
    (h : groupScope sc g = some (r, src)) :
    src.f ∈ src.p.recordsOf src.m ∧ nominalHeader src = nominalHeader sc ∧ src.p = sc.p := by
  unfold groupScope at h
  split at h
  · split at h
    · split at h
      · obtain ⟨dst, scope, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact scope_same scope
      · contradiction
    · contradiction
  · contradiction

theorem expansion_headed {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument} (h : Expands sc pt s ws xs) :
    sc.f ∈ sc.p.recordsOf sc.m → InterfacesRecorded sc.p → ∀ x ∈ xs, Headed (nominalHeader sc) x := by
  induction h with
  | nil => intro _ _ x hx; cases hx
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro f i a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih f i a h
    · exact iy f i a h
  | const => intro _ _ a ha; rw [List.mem_singleton.mp ha]; exact .constant _
  | atom _ _ _ _ _ _ _ _ hn he =>
    intro _ _ b hb
    rw [List.mem_singleton.mp hb]
    exact headed_atom hn he
  | nominal sc pt s q n rest items d ts cs fs args _ _ read _ ih =>
    intro f i b hb
    rw [List.mem_singleton.mp hb]
    obtain ⟨found, targs, get, eq⟩ := shapeTy_name read
    exact .nominal _ _ (typeName_header f i get eq.symm) (ih f i)
  | formal => intro _ _ b hb; rw [List.mem_singleton.mp hb]; exact .fnParam _
  | function sc pt s q n rest items target r args _ _ _ _ _ ih =>
    intro f i b hb
    rw [List.mem_singleton.mp hb]
    exact .function _ _ (ih f i)
  | boundMember sc pt s q r b j src args selected _ _ _ hp _ ih =>
    intro f i a ha
    rw [List.mem_singleton.mp ha]
    exact ih f i selected (List.mem_of_getElem? hp)
  | binding sc pt s q r b bsc target items dst args entries _ hb _ _ _ _ _ _ ia ie =>
    intro f i a ha
    obtain ⟨fb, same, hp⟩ := scope_same hb
    have ib : InterfacesRecorded bsc.p := by rw [hp]; exact i
    rw [← same]
    rcases List.mem_append.mp ha with h | h
    · exact ia fb ib a h
    · exact ie fb ib a h
  | group sc pt s q n rest items r d gi g => intro _ _ a ha; exact headed_forwards sc gi g a ha

private theorem item_headed {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {a : Argument}
    (f : sc.f ∈ sc.p.recordsOf sc.m) (i : InterfacesRecorded sc.p) (h : ItemAt sc pt s w a) :
    Headed (nominalHeader sc) a := by
  obtain ⟨xs, exp, ha⟩ := h
  exact expansion_headed exp f i a ha

theorem use_headed {sc : NameScope} {s : Site} {a : Argument} (f : sc.f ∈ sc.p.recordsOf sc.m)
    (i : InterfacesRecorded sc.p) (constructions : ConstructionKnown sc) (used : Use sc s a) :
    Headed (nominalHeader sc) a := by
  rcases used with call | member | ⟨pt, w, _, hi⟩ | ⟨id, xs, hc, rfl⟩
  · obtain ⟨i', c, _, _, ht⟩ := call
    simp only [TargetOf] at ht
    split at ht
    · obtain ⟨_, _, rfl⟩ := ht
      exact .fnParam _
    · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ht
      exact .fnParam _
    · obtain ⟨args, hx, rfl⟩ := ht
      exact .function _ _ (expansion_headed hx f i)
    · obtain ⟨_, args, hx, rfl⟩ := ht
      exact .function _ _ (expansion_headed hx f i)
    · contradiction
  · obtain ⟨_, gi, g, _, r, isc, hs, mem, _, w, b, _, hi, he⟩ := member
    obtain ⟨fi, same, hp⟩ := group_same hs
    have ii : InterfacesRecorded isc.p := by rw [hp]; exact i
    have hb := item_headed fi ii hi
    rw [same] at hb
    exact hb.substitution (headed_forwards sc gi g) he
  · exact item_headed f i hi
  · refine .nominal _ _ (constructions _ _ _ hc) ?_
    obtain ⟨_, _, _, _, _, ex⟩ := hc
    exact expansion_headed ex f i

theorem useHeaders_of {sc : NameScope} (v : InRecord sc) (i : InterfacesRecorded sc.p)
    (constructions : ConstructionKnown sc) : UseHeaders sc := by
  intro s a used id xs sub
  obtain ⟨_, unit⟩ := v.selected
  exact (use_headed unit.file i constructions used).header sub

end Kernel.L3
