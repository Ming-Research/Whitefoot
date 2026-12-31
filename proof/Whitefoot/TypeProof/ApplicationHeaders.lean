module

public import Whitefoot.TypeProof.ApplicationReports
public import Whitefoot.TypeProof.Calls
public import Whitefoot.TypeProof.ScopeTypes

/-! # The header that a written callable reads

A successful lookup can go through an alias, a published interface or
the current inventory. Compare the first match in each list. No assumption
about the other module's inventory verdict or function bodies is needed.
-/

@[expose] public section


namespace Kernel.L3.ApplicationReports

open Modules (ModId FileId DeclRef DeclView BoundUnit)
open Modules.Selection (bind_ok ok_mapM)

variable {p : Modules.Program} {m n : ModId} {f : FileId} {d : DeclView} {u : BoundUnit}
  {sc : NameScope} {x : String}

private theorem first_record (unit : Modules.boundUnit p = .ok u) (mem : n ∈ u.modules)
    (nonbundle : p.isBundleModule n = false) :
    ∃ tail, p.recordsOf n = n.interfaceFile :: tail := by
  unfold Modules.boundUnit at unit
  cases main : p.main with
  | bundle files =>
    simp only [main] at unit
    obtain ⟨_, _, unit⟩ := bind_ok unit
    obtain ⟨_, _, unit⟩ := bind_ok unit
    obtain ⟨_, recs, unit⟩ := bind_ok unit
    cases unit
    have lib := (List.mem_cons.mp mem).resolve_left (by
      intro e; subst n; simp [Modules.Program.isBundleModule, main] at nonbundle)
    obtain ⟨_, ok⟩ := ok_mapM recs n lib
    obtain ⟨_, records, _⟩ := bind_ok ok
    exact interface_first nonbundle records
  | graph root =>
    simp only [main] at unit
    obtain ⟨_, _, unit⟩ := bind_ok unit
    obtain ⟨_, _, unit⟩ := bind_ok unit
    obtain ⟨_, recs, unit⟩ := bind_ok unit
    cases unit
    obtain ⟨_, ok⟩ := ok_mapM recs n mem
    obtain ⟨_, records, _⟩ := bind_ok ok
    exact interface_first nonbundle records

private theorem interface_file (notBundle : p.isBundleModule n = false) (hf : f ∈ p.recordsOf n)
    (iface : Modules.isInterface f = true) : f = n.interfaceFile := by
  have dir : f.1 = n.dir := by
    simp only [Modules.Program.recordsOf, notBundle, Bool.false_eq_true, ↓reduceIte] at hf
    rcases List.mem_append.mp hf with header | impl
    · split at header
      · rw [List.mem_singleton.mp header]; rfl
      · contradiction
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp impl
      rfl
  exact Prod.ext dir (eq_of_beq iface)

def matchesFn (x : String) (d : DeclView) := d.name == x && d.kind == .func

def rowFn (x : String) (row : FileId × DeclView) := matchesFn x row.2

private theorem matchedFn (h : matchesFn x d = true) : d.name = x ∧ d.kind = .func := by
  unfold matchesFn at h
  obtain ⟨name, kind⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq name, ?_⟩
  cases k : d.kind <;> rw [k] at kind <;> first | rfl | cases kind

def here (p : Modules.Program) (x : String) (d : DeclView) (f : FileId) :=
  (p.view f).decls.any fun a => a.name == x && decide (a = d)

private theorem here_of_mem (mem : d ∈ (p.view f).decls) (eq : d.name = x) : here p x d f = true :=
  List.any_eq_true.mpr ⟨d, mem, by simp [eq]⟩

-- If every copy of the chosen declaration survives the inventory filter,
-- the file search must stop at the file that supplied the first match.
private theorem file_search {keep : FileId × DeclView → Bool} (files : List FileId)
    (eq : d.name = x) (kind : d.kind = .func)
    (retained : ∀ g, keep (g, d) = true)
    (found : (((files.flatMap fun g => (p.view g).decls.map (g, ·)).filter keep).find? (rowFn x))
      = some (f, d)) :
    files.find? (here p x d) = some f := by
  induction files with
  | nil => contradiction
  | cons g files ih =>
    rw [List.flatMap_cons, List.filter_append, List.find?_append] at found
    cases head : (((p.view g).decls.map (g, ·)).filter keep).find? (rowFn x) with
    | some row =>
      rw [head] at found
      change some row = some (f, d) at found
      cases found
      obtain ⟨a, mem, pair⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_of_find?_eq_some head)).1
      cases pair
      rw [List.find?_cons_of_pos (here_of_mem mem eq)]
    | none =>
      have skip : here p x d g = false := by
        apply Bool.eq_false_iff.mpr
        intro has
        obtain ⟨a, ha, same⟩ := List.any_eq_true.mp has
        have e : a = d := of_decide_eq_true (Bool.and_eq_true_iff.mp same).2
        subst a
        have no := List.find?_eq_none.mp head (g, d)
          (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, ha, rfl⟩, retained g⟩)
        have yes : rowFn x (g, d) = true := by
          simp only [rowFn, matchesFn, eq, kind, beq_self_eq_true, Bool.true_and]
          <;> rfl
        simp [yes] at no
      rw [head] at found
      rw [List.find?_cons, skip]
      exact ih found

def Chosen (p : Modules.Program) (n : ModId) (x : String) (d : DeclView) : Prop :=
  ∃ f, declSource p (.decl n x) d = some (n, f) ∧
    (Modules.inventory p n).find? (rowFn x) = some (f, d)

private theorem from_inventory (unit : Modules.boundUnit p = .ok u) (mem : n ∈ u.modules)
    (found : (Modules.inventory p n).find? (rowFn x) = some (f, d)) :
    Chosen p n x d := by
  have matched := List.find?_some found
  obtain ⟨eq, kind⟩ := matchedFn (x := x) (d := d) matched
  refine ⟨f, ?_, found⟩
  suffices files : (p.recordsOf n).find? (here p x d) = some f by
    unfold declSource
    exact congrArg (Option.map (fun g => (n, g))) files
  unfold Modules.inventory at found
  have kept := List.mem_filter.mp (List.mem_of_find?_eq_some found)
  by_cases published : (Modules.isInterface f && !p.isBundleModule n) = true
  · have iface := (Bool.and_eq_true_iff.mp published).1
    have nonbundle : p.isBundleModule n = false := by simpa using (Bool.and_eq_true_iff.mp published).2
    obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp kept.1
    obtain ⟨_, hd, pair⟩ := List.mem_map.mp hit
    cases pair
    obtain ⟨_, first⟩ := first_record unit mem nonbundle
    rw [← interface_file nonbundle hg iface] at first
    rw [first, List.find?_cons_of_pos (here_of_mem hd eq)]
  · refine file_search (p.recordsOf n) eq kind ?_ found
    intro g
    have ok := kept.2
    simp only [Bool.or_eq_true] at ok ⊢
    rcases ok with ((iface | bundle) | other) | no
    · have bundle : p.isBundleModule n = true := by simpa [iface] using published
      exact .inl (.inl (.inr bundle))
    · exact .inl (.inl (.inr bundle))
    · exact .inl (.inr other)
    · exact .inr no

private theorem from_interface (first : ∃ tail, p.recordsOf n = n.interfaceFile :: tail)
    (hit : (p.view n.interfaceFile).decls.find? (matchesFn x) = some d) :
    Chosen p n x d := by
  obtain ⟨tail, files⟩ := first
  have matched := List.find?_some hit
  have eq := (matchedFn matched).1
  refine ⟨n.interfaceFile, ?_, ?_⟩
  · change ((p.recordsOf n).find? (here p x d)).map (n, ·) = some (n, n.interfaceFile)
    rw [files, List.find?_cons_of_pos (here_of_mem (List.mem_of_find?_eq_some hit) eq), Option.map_some]
  · simp only [Modules.inventory, moduleDecls, files, List.flatMap_cons, List.filter_append]
    rw [List.find?_append]
    have preserved (keep : FileId × DeclView → Bool)
        (all : ∀ a, keep (n.interfaceFile, a) = true) :
        (((p.view n.interfaceFile).decls.map (n.interfaceFile, ·)).filter keep).find? (rowFn x) =
          some (n.interfaceFile, d) := by
      rw [List.filter_eq_self.mpr (by
        intro row m
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp m
        exact all a), List.find?_map]
      exact congrArg (Option.map (n.interfaceFile, ·)) hit
    rw [preserved] <;> first | rfl | (intro a; rfl)

private theorem choose (unit : Modules.boundUnit p = .ok u) (home : m ∈ u.modules)
    (file : f ∈ p.recordsOf m) (mem : n ∈ u.modules)
    (kind : d.kind = .func) (origin : Scope.DeclLookup p m f d (.decl n x)) :
    Chosen p n x d := by
  obtain ⟨allowed, dom, lookup⟩ := origin
  unfold Modules.lookupIn at lookup
  have matched := List.find?_some lookup
  change (d.name == x && d.kind.domain == dom) = true at matched
  have domain := (Bool.and_eq_true_iff.mp matched).2
  rw [kind] at domain
  have eq : dom = .callable := by cases dom <;> first | rfl | cases domain
  subst dom
  have pred : (fun a : DeclView => a.name == x && a.kind.domain == .callable) = matchesFn x := by
    funext a
    unfold matchesFn
    cases a.kind <;> rfl
  rw [pred] at lookup
  by_cases same : n = m
  · subst n
    simp only [beq_self_eq_true, ↓reduceIte, Modules.visibleDecls] at lookup
    split at lookup
    next iface =>
      have hb : p.isBundleModule m = false := by simpa using (Bool.and_eq_true_iff.mp iface).2
      rw [interface_file hb file (Bool.and_eq_true_iff.mp iface).1] at lookup
      exact from_interface (first_record unit home hb) lookup
    · rw [List.find?_map] at lookup
      obtain ⟨⟨g, a⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp lookup
      exact from_inventory unit home (f := g) hit
  · have hb := Modules.Selection.foreign_module unit home allowed same
    rw [ite_eq_right (fun e => same (eq_of_beq e))] at lookup
    exact from_interface (first_record unit mem hb) lookup

/-- The lexical domain also contains named constants. The callable
role filters those out, including for qualified paths. -/
theorem function_kind {sc : NameScope} {u : NameUse} {r d cls}
    (dom : u.domain = .lexical) (admits : u.admits = [.function, .fnParam])
    (get : lookup sc u = .ok (.target (.decl r d) cls)) : d.kind = .func := by
  have facts : cls ∈ kindClasses d.kind ∧ u.admits.contains cls = true := by
    cases single : u.path.single? with
    | none =>
      unfold lookup at get
      simp only [single] at get
      split at get <;> cases get
      rename_i eq
      have mem : Found.target (.decl r d) cls ∈ [Found.target (.decl r d) cls] := List.mem_cons_self
      rw [← eq] at mem
      obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨_, hc, he⟩ := List.mem_map.mp hm
      cases he
      exact List.mem_filter.mp hc
    | some name =>
      have alone := lookupUnique sc u _ (by simp [dom]) (by rw [single]; rfl) get
      have hm : Found.target (.decl r d) cls ∈ sc.candidates u := by rw [alone]; simp
      simp only [NameScope.candidates, single] at hm
      obtain ⟨mem, ok⟩ := List.mem_filter.mp hm
      rcases List.mem_append.mp mem with localName | target
      · obtain ⟨_, _, he⟩ := List.mem_map.mp localName
        cases he
      rw [dom] at target
      simp only [moduleCandidates, List.append_nil] at target
      have orig := (PartTypes.candidate_mem _ _ [] target).resolve_left (by simp)
      obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp orig
      obtain ⟨_, hc, he⟩ := List.mem_map.mp hm
      cases he
      exact ⟨(List.mem_filter.mp hc).1, ok⟩
  obtain ⟨hc, yes⟩ := facts
  rw [admits] at yes
  cases hk : d.kind <;> simp [hk, kindClasses] at hc
  all_goals first | rfl | (subst cls; cases yes) | (rcases hc with rfl | rfl <;> cases yes)

/-- The header of the function selected by a lexical lookup, in its
own file. The direct call also uses this file for its signature. -/
theorem sourceHeader {q : Modules.Path} {pt s r cls}
    (unit : Selection.InUnit u sc) (path : q ∈ sc.d.paths)
    (get : lookup sc (fnArgUse q pt s) = .ok (.target (.decl r d) cls)) :
    ∃ n f, r = .decl n d.name ∧ declSource sc.p r d = some (n, f) ∧
      functionHeader sc r = some (header (NameScope.of sc.pr sc.l3 sc.p n f d)) := by
  have kind := function_kind (u := fnArgUse q pt s) rfl rfl get
  have origin : Scope.DeclLookup sc.p sc.m sc.f d r := by
    have res := lookupExtendsResolve _ _ _ _ get
    split at res
    · obtain ⟨_, _, h⟩ := res
      exact Scope.pathLookup h
    · rcases res with ⟨_, _, h⟩ | ⟨_, impossible⟩
      · exact Scope.nameLookup h
      · cases impossible
  cases r with
  | prel => exact False.elim origin
  | decl n x =>
    have mem := unit.declaration (use := fnArgUse q pt s) (Or.inr path) get
    obtain ⟨file, source, hit⟩ := choose (n := n) (x := x) unit.formed unit.home unit.file mem kind origin
    have matched := List.find?_some hit
    have name := (matchedFn (x := x) (d := d) matched).1
    refine ⟨n, file, by rw [name], source, ?_⟩
    change (Modules.inventory sc.p n).find? (fun a => a.2.name == x && a.2.kind == .func) =
      some (file, d) at hit
    simp only [functionHeader, boundaryScope, inventoryScope, hit, Option.bind_eq_bind,
      Option.bind_some] <;> rfl

theorem directSourceHeader {cx : TCtx} {pt : Point} {c : Modules.CallW}
    (unit : Selection.InUnit u cx.sc) (path : c.callee ∈ cx.sc.d.paths)
    (call : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d)) :
    directHeader cx.sc (.decl m d.name) =
      some (header (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d)) := by
  obtain ⟨r, _, get, file⟩ := Selection.callee_source call
  obtain ⟨n, g, rfl, source, hdr⟩ := sourceHeader unit path get
  cases source.symm.trans file
  exact hdr

theorem ordinary {q : Modules.Path} {pt s qualifier target r}
    (selected : fnArgTarget sc q pt s qualifier = .ok target)
    (ref : target.ordinaryRef = some r) :
    ordinaryFnArgTarget sc q pt s = .ok target := by
  unfold fnArgTarget at selected
  dsimp only at selected
  split at selected
  · split at selected
    · split at selected <;> cases selected
      cases ref
    · contradiction
  · split at selected
    · split at selected <;> cases selected
      cases ref
    · contradiction
  · split at selected
    · exact selected
    · contradiction

theorem callableHeaders (unit : Selection.InUnit u sc) : CallableHeaders sc := by
  intro q path pt s qualifier target r ks selected ref expected
  have get := ordinary selected ref
  unfold ordinaryFnArgTarget at get
  split at get
  next id d cls lookupOk =>
    cases get
    change some id = some r at ref
    cases ref
    obtain ⟨n, f, _, source, hdr⟩ := sourceHeader unit path lookupOk
    cases Option.some.inj (hdr.symm.trans expected)
    simp only [callableParams, functionParams, lookupOk, scopeOf, source, Option.map_some,
      Option.getD_some] <;> exact (header_eq _).symm
  next name dom cls lookupOk =>
    cases get
    change some (DeclRef.prel name) = some r at ref
    cases ref
    cases sig : sc.l3.prelSig name <;>
      simp only [functionHeader, sig, Option.map_none, Option.map_some] at expected
    · contradiction
    · cases expected
      simp only [callableParams, functionParams, lookupOk, sig, Option.map_some, Option.getD_some]
  · split at get <;> cases get
    cases ref
  · contradiction
  · contradiction

theorem pureResult (x : Option CalleeIs) :
    (Id.run ((pure x : TM (Option CalleeIs)).run {})).1 = x := rfl

/-- A call's prelude callee is the target of the lookup of its name. -/
theorem prelude_callee {cx : TCtx} {pt : Point} {k : Modules.CallW} {n : String}
    (h : (Id.run ((resolveCallee cx pt k).run {})).1 = some (.prelude n)) :
    ∃ dm cl, lookup cx.sc (fnArgUse k.callee pt k.site) = .ok (.target (.prelude n dm) cl) := by
  simp only [resolveCallee] at h
  split at h
  · cases hl : lookup cx.sc (typeCalleeUse k.callee pt k.member k.site) with
    | error miss =>
      simp only [typeCallee, hl] at h
      split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h
    | ok x =>
      simp only [typeCallee, hl, pureResult] at h
      repeat' split at h
      all_goals cases h
  · split at h
    · split at h <;> simp only [pureResult] at h <;> cases h
    · split at h <;> simp only [pureResult] at h <;> cases h
    next n' dm cl hl =>
      simp only [pureResult] at h
      cases h
      exact ⟨dm, cl, hl⟩
    · simp only [pureResult] at h; cases h
    · split at h
      · simp only [pureResult] at h; cases h
      · split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h

end Kernel.L3.ApplicationReports
