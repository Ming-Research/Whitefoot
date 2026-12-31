module

public import Whitefoot.TypeProof.ScopeTypes

/-! # The signature selected by a source call

A call reads the declaration in its own file, with that file's aliases.
The inventory also reads that file, including when it omits a separate
implementation of the same function.
-/

@[expose] public section


namespace Kernel.L3.RootValues

open Modules (ModId FileId DeclView DeclRef CallW)

variable {sc : NameScope} {p : Modules.Program} {m : ModId} {f : FileId} {d : DeclView}

private theorem insert_mem {lt : String → String → Bool} {x y : String} {xs : List String}
    (mem : x ∈ Modules.insertBy lt y xs) : x = y ∨ x ∈ xs := by
  induction xs with
  | nil => exact .inl (List.mem_singleton.mp mem)
  | cons a xs ih =>
    rw [Modules.insertBy] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | h
      · exact .inr List.mem_cons_self
      exact (ih h).imp_right (List.mem_cons_of_mem _)
    · exact List.mem_cons.mp mem

private theorem sorted_mem {lt : String → String → Bool} {x : String} {xs : List String}
    (mem : x ∈ Modules.sortBy lt xs) : x ∈ xs := by
  unfold Modules.sortBy at mem
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.foldr_cons] at mem
    exact List.mem_cons.mpr ((insert_mem mem).imp_right ih)

/-- A record with the interface's name is the interface record, which
is then listed first. -/
private theorem firstInterface (graph : p.isBundleModule m = false)
    (hf : f ∈ p.recordsOf m) (interface : Modules.isInterface f = true) :
    f = m.interfaceFile ∧ ∃ rest, p.recordsOf m = m.interfaceFile :: rest := by
  simp only [Modules.Program.recordsOf, graph, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  rcases List.mem_append.mp hf with head | impl
  · split at head <;> try contradiction
    refine ⟨List.mem_singleton.mp head, ?_⟩
    split
    · exact ⟨_, List.singleton_append⟩
    · contradiction
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp impl
    have name : x = "module.wfm" := eq_of_beq interface
    subst x
    have listed := (List.mem_filter.mp (sorted_mem hx)).1
    refine ⟨rfl, ?_⟩
    split
    · exact ⟨_, List.singleton_append⟩
    · rename_i absent
      exact absurd (List.elem_eq_true_of_mem listed) absent

theorem lexicalClass {u : NameUse} {r : DeclRef} {cls : DeclClass}
    (lex : u.domain = .lexical) (admits : u.admits = [.function, .fnParam])
    (get : lookup sc u = .ok (.target (.decl r d) cls)) : d.kind = .func := by
  suffices cls ∈ kindClasses d.kind ∧ cls ∈ u.admits by
    rw [admits] at this
    cases k : d.kind <;> simp [k, kindClasses] at this <;> grind
  cases single : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [single] at get
    split at get <;> cases get
    rename_i eq
    have mem : Found.target (.decl r d) cls ∈ [Found.target (.decl r d) cls] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨c, inside, e⟩ := List.mem_map.mp hc
    cases e
    obtain ⟨a, b⟩ := List.mem_filter.mp inside
    exact ⟨a, by simpa using b⟩
  | some n =>
    have alone := PartTypes.single_nonlabel (by rw [lex]; rfl) single get
    have mem : Found.target (.decl r d) cls ∈ sc.candidates u := by rw [alone]; simp
    simp only [NameScope.candidates, single, lex] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | mod
    · obtain ⟨_, _, e⟩ := List.mem_map.mp loc
      cases e
    simp only [moduleCandidates, List.append_nil] at mod
    have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
    obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp orig
    obtain ⟨c, inside, e⟩ := List.mem_map.mp hc
    cases e
    exact ⟨(List.mem_filter.mp inside).1, by simpa [Found.cls] using adm⟩

private theorem visible {name : String} {dom} (file : sc.f ∈ sc.p.recordsOf sc.m)
    (graph : sc.p.isBundleModule m = false)
    (get : Modules.lookupIn sc.p sc.m sc.f m name dom = some d) :
    d ∈ (sc.p.view m.interfaceFile).decls ∨ ∃ g, (g,d) ∈ Modules.inventory sc.p m := by
  unfold Modules.lookupIn at get
  have mem := List.mem_of_find?_eq_some get
  split at mem
  · rename_i home
    have eq : m = sc.m := eq_of_beq home
    subst m
    unfold Modules.visibleDecls at mem
    split at mem
    · rename_i here
      have same := (firstInterface graph file (Bool.and_eq_true_iff.mp here).1).1
      exact .inl (same ▸ mem)
    obtain ⟨⟨g, other⟩, hm, e⟩ := List.mem_map.mp mem
    cases e
    exact .inr ⟨g, hm⟩
  · exact .inl mem

/-- declSource returns the first occurrence of the resolved declaration.
If a body of the same spelling is dropped, the lookup must have found
the interface declaration, even when the records are structurally equal. -/
private theorem sourceMember {r : DeclRef} {u : NameUse} {cls}
    (file : sc.f ∈ sc.p.recordsOf sc.m) (kind : d.kind = .func)
    (get : lookup sc u = .ok (.target (.decl r d) cls))
    (src : declSource sc.p r d = some (m, f)) : (f, d) ∈ Modules.inventory sc.p m := by
  cases r with
  | prel => cases src
  | decl n name =>
    rw [declSource] at src
    obtain ⟨g, chosen, eq⟩ := Option.map_eq_some_iff.mp src
    obtain ⟨moduleEq, fileEq⟩ := Prod.mk.inj eq
    subst m f
    have hit := List.find?_some chosen
    obtain ⟨b, hb, ok⟩ := List.any_eq_true.mp hit
    obtain ⟨same, equal⟩ := Bool.and_eq_true_iff.mp ok
    have eqd : b = d := of_decide_eq_true equal
    subst b
    have mem : (g,d) ∈ moduleDecls sc.p n :=
      List.mem_flatMap.mpr ⟨g, List.mem_of_find?_eq_some chosen, List.mem_map.mpr ⟨d, hb, rfl⟩⟩
    let ds := (moduleDecls sc.p n).filter fun x =>
      Modules.isInterface x.1 && !sc.p.isBundleModule n && x.2.kind == .func
    refine List.mem_filter.mpr ⟨mem, ?_⟩
    change (Modules.isInterface g || sc.p.isBundleModule n || d.kind != .func ||
      !(ds.any (·.2.name == d.name))) = true
    cases graph : sc.p.isBundleModule n with
    | true => simp
    | false =>
      cases dropped : ds.any (·.2.name == d.name) with
      | false => simp
      | true =>
        obtain ⟨⟨fi, di⟩, hi, _⟩ := List.any_eq_true.mp dropped
        obtain ⟨hm, test⟩ := List.mem_filter.mp hi
        obtain ⟨k, hk, row⟩ := List.mem_flatMap.mp hm
        obtain ⟨_, _, pair⟩ := List.mem_map.mp row
        cases pair
        have first := (firstInterface graph hk (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp test).1).1).2
        have resolved := lookupExtendsResolve sc u _ _ get
        have found : ∃ dom, Modules.lookupIn sc.p sc.m sc.f n name dom = some d := by
          split at resolved
          · obtain ⟨_, _, h⟩ := resolved
            exact (Scope.pathLookup h).2
          · rcases resolved with ⟨_, _, h⟩ | ⟨_, h⟩
            · exact (Scope.nameLookup h).2
            · cases h
        obtain ⟨dom, lookupOk⟩ := found
        have there : d ∈ (sc.p.view n.interfaceFile).decls := by
          rcases visible file graph lookupOk with h | ⟨other, h⟩
          · exact h
          obtain ⟨raw, keep⟩ := List.mem_filter.mp h
          change (Modules.isInterface other || sc.p.isBundleModule n || d.kind != .func ||
            !(ds.any (·.2.name == d.name))) = true at keep
          have iface : Modules.isInterface other = true := by
            have ne : (d.kind != .func) = false := by rw [kind]; rfl
            simpa [graph, ne, dropped] using keep
          obtain ⟨k, hk, row⟩ := List.mem_flatMap.mp raw
          obtain ⟨_, hd, pair⟩ := List.mem_map.mp row
          cases pair
          exact (firstInterface graph hk iface).1 ▸ hd
        obtain ⟨rest, records⟩ := first
        have yes : (sc.p.view n.interfaceFile).decls.any
            (fun x => x.name == name && decide (x = d)) = true :=
          List.any_eq_true.mpr ⟨d, there, by simp [same]⟩
        simp only [records, List.find?_cons, yes, Option.some.injEq] at chosen
        subst g
        rfl

/-- A callable found by lexical lookup, as a callee or a function
argument, is the declaration its module's inventory supplies. -/
theorem lookupBoundary {u : NameUse} {r : DeclRef} {cls : DeclClass}
    (file : sc.f ∈ sc.p.recordsOf sc.m) (unique : Modules.InventoryOnce sc.p m)
    (lex : u.domain = .lexical) (admits : u.admits = [.function, .fnParam])
    (lookupOk : lookup sc u = .ok (.target (.decl r d) cls)) (src : declSource sc.p r d = some (m, f)) :
    boundaryScope sc.pr sc.l3 sc.p (.decl m d.name) = some (NameScope.of sc.pr sc.l3 sc.p m f d) := by
  have kind := lexicalClass lex admits lookupOk
  have mem := sourceMember file kind lookupOk src
  rw [boundaryScope]
  cases found : (Modules.inventory sc.p m).find? (fun x => x.2.name == d.name && x.2.kind == .func) with
  | none =>
    have no := List.find?_eq_none.mp found (f, d) mem
    simp [kind] at no
    contradiction
  | some pair =>
    obtain ⟨a, other⟩ := pair
    have hit := List.find?_some found
    obtain ⟨name, fn⟩ := Bool.and_eq_true_iff.mp hit
    have eq := unique (a, other) (List.mem_of_find?_eq_some found) (f, d) mem
      (eq_of_beq name) (congrArg Modules.DeclKind.domain ((GeneratedProof.func_of_beq fn).trans kind.symm))
    cases eq
    simp [inventoryScope, found]

theorem sourceBoundary {inv : Inventory} {pt : Point} {c : CallW}
    (file : sc.f ∈ sc.p.recordsOf sc.m) (unique : Modules.InventoryOnce sc.p m)
    (get : Scope.resolved sc inv pt c = some (.source m f d)) :
    boundaryScope sc.pr sc.l3 sc.p (.decl m d.name) = some (NameScope.of sc.pr sc.l3 sc.p m f d) := by
  obtain ⟨_, _, _, lex, admits, _, _, lookupOk, src⟩ :=
    Selection.calleeLookup (cx := TCtx.of sc inv) (pt := pt) (c := c) get
  exact lookupBoundary file unique lex admits lookupOk src

end Kernel.L3.RootValues
