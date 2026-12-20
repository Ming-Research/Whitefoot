import Whitefoot.TypeProof.Instances

/-! # Written cycles in one module (L3, part 13a)

A use can read arguments in a binding's record or a member in its
interface. Each change of scope follows a module dependency. Only the
two ends of a written arc need to belong to the bound unit.
-/

namespace Kernel
namespace L3.WrittenCycles

open Modules (ModId DeclRef DeclView FileId Site Params DependsOn)

variable {p : Modules.Program} {m n k : ModId} {pr : Params} {f : FileId}
  {dom : Modules.Domain} {name : String} {d : DeclView} {q : Modules.Path}
  {sc : NameScope} {pt : Point} {s : Site}

/-! ## From TYPE-6 and MOD-5 to a module's row -/

private theorem alias_decl {a : Modules.AliasView}
    (h : Modules.aliasTarget p m f a = .target (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals grind only

private theorem resolve_name_decl {x : String}
    (h : Modules.resolveName pr p m f dom x = some (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      exact alias_decl ht
    · contradiction
  · split at h
    · cases h
      simp [Modules.Program.mayName]
    · split at h <;> cases h

private theorem resolve_path_decl
    (h : Modules.resolvePath pr p m f dom q = some (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  unfold Modules.resolvePath at h
  split at h
  · exact resolve_name_decl h
  · split at h
    · split at h
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        assumption
      · contradiction
    · contradiction

private theorem lookup_decl (res : LookupExtendsResolve) {u : NameUse} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.decl (.decl n name) d) c)) :
    sc.p.mayName sc.m n = true := by
  have hr := res sc u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    exact resolve_path_decl hp
  · rcases hr with ⟨_, _, hn⟩ | extra
    · exact resolve_name_decl hn
    · grind only

/-- Permit any number of changes of record, including none. -/
private def Along (p : Modules.Program) (m n : ModId) : Prop :=
  m = n ∨ Modules.Reaches (DependsOn p) m n

private theorem join_rows (h : Modules.Reaches (DependsOn p) m n)
    (g : Modules.Reaches (DependsOn p) n k) : Modules.Reaches (DependsOn p) m k := by
  induction h with
  | step e => exact .trans e g
  | trans e _ ih => exact .trans e (ih g)

private theorem Along.trans (h : Along p m n) (g : Along p n k) : Along p m k := by
  rcases h with rfl | h
  · exact g
  rcases g with rfl | g
  · exact .inr h
  exact .inr (join_rows h g)

private theorem along_row (h : p.mayName m n = true) : Along p m n := by
  simp only [Modules.Program.mayName, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact h.elim (fun e => .inl e.symm) (fun e => .inr (.step e))

private def RefFrom (p : Modules.Program) (m : ModId) : DeclRef → Prop
  | .decl n _ => Along p m n
  | .prel _ => True

private def TypeFrom (p : Modules.Program) (m : ModId) : DeclId → Prop
  | .program n _ => Along p m n
  | _ => True

variable {r : DeclRef} {id : DeclId}

private theorem lookup_ref (res : LookupExtendsResolve) {u : NameUse} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.decl r d) c)) : RefFrom sc.p sc.m r := by
  cases r with
  | prel => trivial
  | decl => exact along_row (lookup_decl res h)

private theorem path_ref (h : Modules.resolvePath pr p m f dom q = some (.decl r d)) :
    RefFrom p m r := by
  cases r with
  | prel => trivial
  | decl => exact along_row (resolve_path_decl h)

/-- An alias of a variant reaches the enum through the same graph row
as an alias of a declaration. A qualified path never selects a variant
directly in the module domain. -/
private theorem variant_name {x v : String}
    (h : Modules.resolveName pr p m f dom x = some (.variant (.decl n name) d v)) :
    p.mayName m n = true := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      simp only [Modules.aliasTarget] at ht
      repeat' split at ht
      all_goals cases ht
      all_goals grind only
    · contradiction
  · split at h
    · cases h
    · split at h <;> cases h

private theorem variant_ref (res : LookupExtendsResolve) {u : NameUse} {v : String} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.variant r d v) c)) : RefFrom sc.p sc.m r := by
  cases r with
  | prel => trivial
  | decl =>
    apply along_row
    have hr := res sc u _ _ h
    split at hr
    · obtain ⟨_, _, hp⟩ := hr
      unfold Modules.resolvePath at hp
      split at hp
      · exact variant_name hp
      · split at hp
        · split at hp
          · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hp
            cases e
          · contradiction
        · contradiction
    · rcases hr with ⟨_, _, hn⟩ | extra
      · exact variant_name hn
      · grind only

private theorem fn_ref (res : LookupExtendsResolve) (h : fnTarget sc q pt s = some r) :
    RefFrom sc.p sc.m r := by
  unfold fnTarget at h
  split at h
  · rename_i hr
    cases h
    exact lookup_ref res hr
  · cases h
    trivial
  · contradiction

private theorem type_of_ref {root : Modules.DirId} (hr : RefFrom p m r) :
    TypeFrom p m (DeclId.ofRef root r) := by
  cases r with
  | prel => trivial
  | decl =>
    simp only [DeclId.ofRef]
    split
    · trivial
    · exact hr

private theorem source_of_ref (hr : RefFrom p m r) (h : declSource p r d = some (n, f)) :
    Along p m n := by
  cases r with
  | prel => cases h
  | decl =>
    unfold declSource at h
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact hr

/-- Both kinds of group read the declaration in its own module and
continue with the very same program. -/
private theorem scope_from {other : NameScope} (hr : RefFrom sc.p sc.m r)
    (h : scopeOf sc r d = some other) :
    other.p = sc.p ∧ Along sc.p sc.m other.m := by
  obtain ⟨⟨_, _⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, source_of_ref hr hs⟩

private theorem binding_from (res : LookupExtendsResolve) {bsc : NameScope}
    (ht : groupTarget sc pt s q = some (.binding r d)) (hs : scopeOf sc r d = some bsc) :
    bsc.p = sc.p ∧ Along sc.p sc.m bsc.m := by
  apply scope_from _ hs
  unfold groupTarget at ht
  split at ht
  · rename_i hl
    repeat' split at ht
    all_goals cases ht
    exact lookup_ref res hl
  · contradiction

private theorem interface_from {g : Modules.Generic} {isc : NameScope}
    (h : groupScope sc g = some (r, isc)) : isc.p = sc.p ∧ Along sc.p sc.m isc.m := by
  unfold groupScope at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hp
  split at h <;> try contradiction
  obtain ⟨_, hs, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact scope_from (path_ref hp) hs

/-! ## The heads of types, calls and constructions -/

private theorem nominal_from (res : LookupExtendsResolve) {k : Nat} {rest : Modules.TyW}
    {ts : List Ty} {cs : List CArg}
    (h : elabTy sc pt s (.name q k :: rest) = .ok (.named id ts cs)) :
    TypeFrom sc.p sc.m id := by
  obtain ⟨found, args, hl, he⟩ := elabTy_name h
  simp only [namedTy] at he
  repeat' split at he
  all_goals cases he
  all_goals first | exact True.intro | exact type_of_ref (lookup_ref res hl)

private theorem prelude_type {e : Decl} (h : (id, e) ∈ Prelude.decls) : TypeFrom p m id := by
  have allPre : Prelude.decls.all (fun x => match x.1 with
    | .prelude _ => true
    | _ => false) = true := by decide
  have hpre := List.all_eq_true.mp allPre _ h
  cases id <;> first | exact True.intro | contradiction

private def CalleeFrom (sc : NameScope) : Option CalleeIs → Prop
  | some (.source n _ _) => Along sc.p sc.m n
  | some (.construct i _) => TypeFrom sc.p sc.m i
  | _ => True

private theorem callee_from (res : LookupExtendsResolve) (cx : TCtx) (pt : Point) (c : Modules.CallW) :
    CalleeFrom cx.sc (Id.run ((resolveCallee cx pt c).run {})).1 := by
  simp only [resolveCallee]
  split
  · cases hl : lookup cx.sc (typeCalleeUse c.callee pt c.member c.site) with
    | error miss =>
      simp only [typeCallee, hl]
      split <;> exact True.intro
    | ok x =>
      simp only [typeCallee, hl]
      split
      · split
        · trivial
        · exact type_of_ref (lookup_ref res hl)
      · trivial
      · exact type_of_ref (lookup_ref res hl)
      · exact type_of_ref (variant_ref res hl)
      · split
        · rename_i hf
          exact prelude_type (List.mem_of_find?_eq_some hf)
        · trivial
      all_goals exact True.intro
  · split
    · split <;> exact True.intro
    · rename_i hl
      split
      · rename_i hs
        exact source_of_ref (lookup_ref res hl) hs
      · trivial
    · trivial
    · trivial
    · repeat' split
      all_goals exact True.intro

/-! ## The arguments an expansion writes

The recursive premises keep the property for each immediate argument.
In particular they also cover function arguments inside a nominal. -/

private inductive Named (p : Modules.Program) (m : ModId) : Argument → Prop where
  | typeParam (j) : Named p m (.typeParam j)
  | fnParam (j) : Named p m (.fnParam j)
  | constant (c) : Named p m (.constant c)
  | int (b s) : Named p m (.int b s)
  | float (b) : Named p m (.float b)
  | unit : Named p m .unit
  | nominal {i xs} : TypeFrom p m i → (∀ a ∈ xs, Named p m a) → Named p m (.nominal i xs)
  | function {r xs} : RefFrom p m r → (∀ a ∈ xs, Named p m a) → Named p m (.function r xs)

private def ArgsFrom (p : Modules.Program) (m : ModId) (xs : List Argument) : Prop :=
  ∀ a ∈ xs, Named p m a

variable {a b : Argument} {xs ys : List Argument}

private theorem Named.subterm (ha : Named p m a) (h : Subterm a b) : Named p m b := by
  induction h with
  | self => exact ha
  | nominal _ _ x _ hx _ ih =>
    cases ha with
    | nominal _ args => exact ih (args x hx)
  | function _ _ x _ hx _ ih =>
    cases ha with
    | function _ args => exact ih (args x hx)
  | left _ _ _ _ _ ih | right _ _ _ _ _ ih => exact ih (.constant _)

private theorem Named.lift (ha : Named p n a) (h : Along p m n) : Named p m a := by
  induction ha with
  | @nominal i _ hi _ ih =>
    refine .nominal ?_ ih
    cases i <;> first | exact True.intro | exact h.trans hi
  | @function r _ hr _ ih =>
    refine .function ?_ ih
    cases r <;> first | exact True.intro | exact h.trans hr
  | _ => constructor

private theorem ArgsFrom.append (hx : ArgsFrom p m xs) (hy : ArgsFrom p m ys) :
    ArgsFrom p m (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

private theorem ArgsFrom.singleton (h : Named p m a) : ArgsFrom p m [a] := by
  intro b hb
  rwa [List.mem_singleton.mp hb]

private theorem forwards_named (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    ArgsFrom sc.p sc.m (forwards sc gi g) := by
  apply ArgsFrom.append
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    split <;> constructor
  · intro a ha
    obtain ⟨⟨j, name⟩, _, h⟩ := List.mem_filterMap.mp ha
    repeat' split at h
    all_goals cases h
    constructor

private theorem atom_named {t : Ty} (ht : ∀ i ts cs, t ≠ .named i ts cs)
    (ha : typePart a = some t) : Named p m a := by
  cases a <;> simp only [typePart, Option.some.injEq, reduceCtorEq] at ha
  case nominal => exact False.elim (ht _ _ _ ha.symm)
  all_goals constructor

private theorem expands_named (res : LookupExtendsResolve) {ws : List Modules.TyW}
    (h : Expands sc pt s ws xs) : ArgsFrom sc.p sc.m xs := by
  induction h with
  | nil => exact fun _ h => by cases h
  | append _ _ _ _ _ _ _ _ _ ih it => exact ih.append it
  | const => exact ArgsFrom.singleton (.constant _)
  | atom _ _ _ _ _ _ _ _ ht ha => exact ArgsFrom.singleton (atom_named ht ha)
  | nominal _ _ _ _ _ _ _ _ _ _ _ _ _ he _ ih =>
    exact ArgsFrom.singleton (.nominal (nominal_from res he) ih)
  | formal => exact ArgsFrom.singleton (.fnParam _)
  | function _ _ _ _ _ _ _ _ _ _ ht hr _ _ _ ih =>
    exact ArgsFrom.singleton (.function (fn_ref res (fnArgTarget_ordinary_ref ht hr)) ih)
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ ih =>
    exact ArgsFrom.singleton (ih _ (List.mem_of_getElem? hp))
  | binding sc _ _ _ _ _ bsc _ _ _ _ _ ht hs _ _ _ _ _ _ ih ie =>
    obtain ⟨hp, hm⟩ := binding_from res ht hs
    have hb := ih.append ie
    rw [hp] at hb
    exact fun a ha => (hb a ha).lift hm
  | group => exact forwards_named _ _ _

/-! ## Substitution in a member signature -/

private theorem substitute_list_named
    (ih : ∀ a ∈ ys, ∀ b, substitute xs a = some b → Named p m b)
    {zs : List Argument} (h : substituteList xs ys = some zs) : ArgsFrom p m zs := by
  induction ys generalizing zs with
  | nil =>
    simp only [substituteList, Option.some.injEq] at h
    subst zs
    exact fun _ ha => by cases ha
  | cons a ys it =>
    rw [substituteList] at h
    cases ha : substitute xs a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases ht : substituteList xs ys with
      | none => rw [ht] at h; cases h
      | some bs =>
        rw [ht] at h
        cases h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ih a (by simp) _ ha
        · exact it (fun x hx => ih x (List.mem_cons_of_mem _ hx)) ht c hc

private theorem substitute_named (hx : ArgsFrom p m xs) (ha : Named p m a) :
    ∀ b, substitute xs a = some b → Named p m b := by
  induction ha <;> intro b h <;> rw [substitute] at h
  case nominal hi _ ih =>
    obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nominal hi (substitute_list_named ih hs)
  case function hr _ ih =>
    obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .function hr (substitute_list_named ih hs)
  all_goals first
    | (unfold actual at h; exact hx b (List.mem_filter.mp (List.mem_of_getElem? h)).1)
    | (intros; contradiction)
    | (cases h; constructor)

private theorem item_named (res : LookupExtendsResolve) {w : Modules.TyW}
    (h : ItemAt sc pt s w a) : Named sc.p sc.m a := by
  obtain ⟨_, he, ha⟩ := h
  exact expands_named res he a ha

private theorem member_named (res : LookupExtendsResolve) (h : MemberUse sc s a) :
    Named sc.p sc.m a := by
  obtain ⟨_, gi, g, _, _, isc, hg, _, _, _, b, _, hi, hs⟩ := h
  obtain ⟨hp, hm⟩ := interface_from hg
  have hb := item_named res hi
  rw [hp] at hb
  exact substitute_named (forwards_named sc gi g) (hb.lift hm) a hs

/-! ## Written uses -/

private theorem target_named (res : LookupExtendsResolve) {i : Nat} {c : Modules.CallW}
    (h : TargetOf sc i c a) : Named sc.p sc.m a := by
  simp only [TargetOf] at h
  split at h
  · obtain ⟨_, _, rfl⟩ := h
    exact .fnParam _
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact .fnParam _
  · rename_i hc
    have ht := callee_from res (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) (some i) c
    rw [hc] at ht
    obtain ⟨_, he, rfl⟩ := h
    exact .function ht (expands_named res he)
  · obtain ⟨_, _, he, rfl⟩ := h
    exact .function True.intro (expands_named res he)
  · contradiction

private theorem use_named (res : LookupExtendsResolve) (h : Use sc s a) : Named sc.p sc.m a := by
  rcases h with ⟨_, _, _, _, ht⟩ | hm | ⟨_, _, _, hi⟩ | ⟨_, _, hc, rfl⟩
  · exact target_named res ht
  · exact member_named res hm
  · exact item_named res hi
  · obtain ⟨pt, c, _, _, ⟨_, he⟩, hx⟩ := hc
    have ht := callee_from res (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) pt c
    rw [he] at ht
    exact .nominal ht (expands_named res hx)

private theorem written_from (res : LookupExtendsResolve) (h : Written sc s (.decl n name) xs) :
    Along sc.p sc.m n := by
  obtain ⟨a, hu, hf | ⟨_, _, eq, hn⟩⟩ := h
  · cases (use_named res hu).subterm hf with
    | function hr _ => exact hr
  · cases eq
    cases (use_named res hu).subterm hn with
    | nominal hi _ => exact hi

/-! ## Which modules were checked by graph formation -/

open Modules (DirId graphFormation registeredIn stdClose stdFormation boundUnit BoundUnit)
open Modules.Selection (bind_ok graph_ok scan_order)

private theorem pure_ok {α : Type} {x y : α} (h : (pure x : Modules.Formed α) = .ok y) :
    x = y := by
  cases h
  rfl

private def Registered (p : Modules.Program) (m : ModId) : Prop :=
  ∃ root w, graphFormation p root = .ok w ∧ m.pkg ∈ w.order ∧
    m.path ∈ registeredIn (p.graphAt m.pkg)

private theorem own_registered {root : DirId} {w : Modules.Walk}
    (hg : graphFormation p root = .ok w)
    (hm : m ∈ w.order.flatMap fun d =>
      (registeredIn (p.graphAt d)).map fun c => (⟨d, c⟩ : ModId)) : Registered p m := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨root, w, hg, hd, hc⟩

private theorem std_registered {start : List (List String)}
    (h : stdFormation p ((stdClose p start).map fun c => (⟨p.stdRoot, c⟩ : ModId)) = .ok ())
    (hm : m ∈ (stdClose p start).map fun c => (⟨p.stdRoot, c⟩ : ModId)) :
    Registered p m := by
  unfold stdFormation at h
  split at h
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at hm
    contradiction
  · obtain ⟨w, hg, _⟩ := bind_ok h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, w, hg, (graph_ok hg).1, (scan_order (p.graphAt p.stdRoot).rows start).subset hc⟩

variable {u : BoundUnit}

/-- The only possible unregistered module is the source bundle itself. -/
private theorem unit_registered (hu : boundUnit p = .ok u) (hm : m ∈ p.unitModules) :
    m = ⟨p.ownRoot, []⟩ ∨ Registered p m := by
  simp only [Modules.Program.unitModules, hu] at hm
  unfold boundUnit at hu
  split at hu
  · obtain ⟨rs, _, h⟩ := bind_ok hu
    obtain ⟨⟨⟩, hs, h⟩ := bind_ok h
    obtain ⟨recs, _, he⟩ := bind_ok h
    rw [← pure_ok he] at hm
    rcases List.mem_cons.mp hm with eq | hm
    · exact .inl eq
    · exact .inr (std_registered hs hm)
  · obtain ⟨w, hg, h⟩ := bind_ok hu
    obtain ⟨⟨⟩, hs, h⟩ := bind_ok h
    obtain ⟨recs, _, he⟩ := bind_ok h
    rw [← pure_ok he] at hm
    right
    rcases List.mem_append.mp hm with hm | hm
    · exact own_registered hg hm
    · split at hs
      · rename_i eq
        simp [eq] at hm
      · rename_i ne
        simp only [ne] at hm
        exact std_registered hs hm

private theorem no_cycle (acyclic : Modules.AcceptedGraphAcyclic) (hr : Registered p m) :
    ¬ Modules.Reaches (DependsOn p) m m := by
  obtain ⟨root, w, hg, hd, hc⟩ := hr
  exact acyclic p root w hg m.pkg hd m.path hc

private theorem same_module (acyclic : Modules.AcceptedGraphAcyclic) (hu : boundUnit p = .ok u)
    (hm : m ∈ p.unitModules) (hn : n ∈ p.unitModules) (h : Along p m n) (g : Along p n m) :
    m = n := by
  rcases h with eq | h
  · exact eq
  rcases g with eq | g
  · exact eq.symm
  rcases unit_registered hu hm with em | rm
  · rcases unit_registered hu hn with en | rn
    · exact em.trans en.symm
    · exact False.elim (no_cycle acyclic rn (join_rows g h))
  · exact False.elim (no_cycle acyclic rm (join_rows h g))

/-! ## A closed walk of written arcs -/

variable {l3 : L3Params} {x y : DeclRef} {src dst : NameScope}

private theorem scope_data (h : ScopeOf pr l3 p x sc) :
    sc.p = p ∧ sc.m ∈ p.unitModules ∧ x = .decl sc.m sc.d.name := by
  obtain ⟨m, hm, f, d, _, _, rfl, rfl⟩ := h
  exact ⟨rfl, hm, rfl⟩

private theorem scope_module (hx : ScopeOf pr l3 p x src) (hy : ScopeOf pr l3 p x dst) :
    src.m = dst.m := by
  have he := (scope_data hx).2.2.symm.trans (scope_data hy).2.2
  exact (Modules.DeclRef.decl.inj he).1

/-- An edge follows the rows. When its ends agree on a module, the
written use itself witnesses a dependency in that module. -/
private theorem arc_data (res : LookupExtendsResolve) (h : WrittenArc pr l3 p x y) :
    ∃ src dst, ScopeOf pr l3 p x src ∧ ScopeOf pr l3 p y dst ∧ Along p src.m dst.m ∧
      (src.m = dst.m → Arc pr l3 p src.m x y) := by
  obtain ⟨src, site, args, hx, hw, dst, hy⟩ := h
  refine ⟨src, dst, hx, hy, ?_, ?_⟩
  · rw [(scope_data hy).2.2] at hw
    rw [← (scope_data hx).1]
    exact written_from res hw
  · intro e
    exact ⟨⟨x, y, site, site, args, src, dst⟩,
      ⟨src, hx, hy, List.mem_singleton.mpr rfl, List.mem_singleton.mpr e.symm,
        .inl ⟨rfl, rfl, hw⟩⟩, rfl, rfl⟩

private theorem walk_from (res : LookupExtendsResolve) (w : Walk (WrittenArc pr l3 p) x y) :
    ∀ {src dst}, ScopeOf pr l3 p x src → ScopeOf pr l3 p y dst → Along p src.m dst.m := by
  induction w with
  | refl =>
    intro _ _ hx hy
    exact .inl (scope_module hx hy)
  | next _ _ _ e _ ih =>
    intro _ _ hx hy
    obtain ⟨_, _, hs, ht, row, _⟩ := arc_data res e
    rw [scope_module hx hs]
    exact row.trans (ih ht hy)

/-- If the endpoints agree, each intermediate module has a path back
to the first. The row at that module cannot be part of a cycle. -/
private theorem walk_in (res : LookupExtendsResolve) (acyclic : Modules.AcceptedGraphAcyclic)
    (hu : boundUnit p = .ok u) (w : Walk (WrittenArc pr l3 p) x y) :
    ∀ {src dst}, ScopeOf pr l3 p x src → ScopeOf pr l3 p y dst → src.m = dst.m →
      Walk (Arc pr l3 p src.m) x y := by
  induction w with
  | refl =>
    intro _ _ _ _ _
    exact .refl _
  | next x z y e tail ih =>
    intro src dst hx hy eq
    obtain ⟨s, t, hs, ht, row, arc⟩ := arc_data res e
    have ends := (scope_module hs hx).trans eq
    have back := walk_from res tail ht hy
    rw [← ends] at back
    have same := same_module acyclic hu (scope_data hs).2.1 (scope_data ht).2.1 row back
    rw [scope_module hx hs]
    refine .next x z y (arc same) ?_
    rw [same]
    exact ih ht hy (same.symm.trans ends)

end L3.WrittenCycles

open L3.WrittenCycles in
/-- FN-6 and MOD-10, part 13a. Every written cycle occurs in the
dependency judgment of one module. -/
theorem writtenCyclesStayInModule_of_lookup :
    LookupExtendsResolve → Modules.AcceptedGraphAcyclic → WrittenCyclesStayInModule := by
  intro res acyclic pr l3 p u _ hu x y e w
  obtain ⟨src, dst, hx, hy, row, arc⟩ := arc_data res e
  have same := same_module acyclic hu (scope_data hx).2.1 (scope_data hy).2.1 row
    (walk_from res w hy hx)
  refine ⟨src.m, arc same, ?_⟩
  rw [same]
  exact walk_in res acyclic hu w hy hx same.symm

end Kernel
