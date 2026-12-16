import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.Generated

/-! # Paths of the direct calls in the typed view

A lexical lookup searches both callables and values. The record reader
searches only callables. A declaration contributes its own classes. A
prelude name can contribute classes from more than one row.
-/

namespace Kernel.L3.ViewProof

open Modules (DeclRef DeclView Domain Target resolveName resolvePath resolveFn)

variable {sc : NameScope} {q : Modules.Path} {r : DeclRef} {d : DeclView}
  {u : NameUse} {t : Target} {c : DeclClass} {n : String}

private theorem single_path (single : q.single? = some n) (sc : NameScope) (dom : Domain) :
    resolvePath sc.pr sc.p sc.m sc.f dom q = resolveName sc.pr sc.p sc.m sc.f dom n := by
  obtain ⟨root, comps⟩ := q
  cases root <;> try contradiction
  cases comps with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil => cases single; rfl
    | cons => contradiction

private theorem keep_candidate (x : Found) (ys acc : List Found) (mem : x ∈ acc) :
    x ∈ ys.foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) acc := by
  induction ys generalizing acc with
  | nil => exact mem
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact mem
    · exact List.mem_append_left _ mem

/-- A source function found first cannot be dropped by deduplication,
even if a second target happens to have the same text. -/
private theorem first_candidate
    (found : resolveName sc.pr sc.p sc.m sc.f .callable n = some (.decl r d))
    (kind : d.kind = .func) :
    Found.target (.decl r d) .function ∈ moduleCandidates sc .lexical n := by
  have head (x : Found) (xs : List Found) :
      x ∈ (x :: xs).foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) [] := by
    rw [List.foldl_cons]
    exact keep_candidate x xs [x] List.mem_cons_self
  simp only [moduleCandidates, NameDomain.moduleDomains, List.filterMap_cons, found,
    List.flatMap_cons, targetClasses, kind, kindClasses, List.append_nil]
  apply head

private def Lexical (sc : NameScope) (q : Modules.Path) (t : Target) (c : DeclClass) : Prop :=
  c ∈ targetClasses sc.pr sc.l3 t ∧ c ∈ [DeclClass.function, .fnParam] ∧
  (resolvePath sc.pr sc.p sc.m sc.f .callable q = some t ∨
    resolvePath sc.pr sc.p sc.m sc.f .value q = some t) ∧
  ∀ r d, resolvePath sc.pr sc.p sc.m sc.f .callable q = some (.decl r d) →
    d.kind = .func → t = .decl r d

private theorem lexical (dom : u.domain = .lexical) (adm : u.admits = [.function, .fnParam])
    (get : lookup sc u = .ok (.target t c)) : Lexical sc u.path t c := by
  cases hs : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [hs, dom, NameDomain.moduleDomains, adm] at get
    split at get <;> cases get
    rename_i eq
    have mem : Found.target t c ∈ [Found.target t c] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨dst, ht, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
    obtain ⟨same, cls⟩ := Found.target.inj he
    subst dst cl
    obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
    obtain ⟨classes, admits⟩ := List.mem_filter.mp hcl
    refine ⟨classes, List.contains_iff_mem.mp admits, ?_, ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hv
      · exact .inl found
      · obtain rfl := List.mem_singleton.mp hv
        exact .inr found
    · intro r d hit kind
      have first : Found.target (.decl r d) .function ∈ [Found.target t c] := by
        rw [← eq]
        refine List.mem_flatMap.mpr ⟨.decl r d,
          List.mem_filterMap.mpr ⟨.callable, List.mem_cons_self, hit⟩,
          List.mem_map.mpr ⟨.function, List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩⟩
        rw [targetClasses, kind, kindClasses]
        exact List.mem_cons_self
      exact (Found.target.inj (List.mem_singleton.mp first)).1.symm
  | some name =>
    have alone := PartTypes.single_nonlabel (by rw [dom] <;> rfl) hs get
    have mem : Found.target t c ∈ sc.candidates u := by rw [alone]; simp
    simp only [NameScope.candidates, hs, dom, adm] at mem
    obtain ⟨cand, admits⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | moduleCand
    · obtain ⟨_, _, he⟩ := List.mem_map.mp loc
      cases he
    simp only [moduleCandidates, NameDomain.moduleDomains, List.append_nil] at moduleCand
    have orig := (PartTypes.candidate_mem _ _ [] moduleCand).resolve_left (by simp)
    obtain ⟨dst, ht, hc⟩ := List.mem_flatMap.mp orig
    obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
    obtain ⟨same, cls⟩ := Found.target.inj he
    subst dst cl
    obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
    refine ⟨(List.mem_filter.mp hcl).1, List.contains_iff_mem.mp admits, ?_, ?_⟩
    · rw [single_path hs, single_path hs]
      rcases List.mem_cons.mp hm with rfl | hv
      · exact .inl found
      · obtain rfl := List.mem_singleton.mp hv
        exact .inr found
    · intro r d hit kind
      rw [single_path hs] at hit
      have first : Found.target (.decl r d) .function ∈ sc.candidates u := by
        simp only [NameScope.candidates, hs, dom, adm]
        exact List.mem_filter.mpr ⟨List.mem_append_right _ (first_candidate hit kind), rfl⟩
      rw [alone] at first
      exact (Found.target.inj (List.mem_singleton.mp first)).1.symm

private theorem no_value_function (kind : d.kind = .func)
    (hit : resolvePath sc.pr sc.p sc.m sc.f .value q = some (.decl r d)) : False := by
  have impossible {ds : List DeclView} {name : String}
      (get : ds.find? (fun x => x.name == name && x.kind.domain == .value) = some d) : False := by
    have bad := (Bool.and_eq_true_iff.mp (List.find?_some get)).2
    rw [kind] at bad
    cases bad
  unfold resolvePath at hit
  split at hit
  · unfold resolveName at hit
    split at hit
    · split at hit
      · split at hit
        · rename_i domains
          cases hit
          rw [Target.domains, kind] at domains
          cases domains
        · contradiction
      · contradiction
    · split at hit
      · rename_i decl get
        cases hit
        exact impossible get
      · split at hit <;> cases hit
  · split at hit <;> try contradiction
    split at hit <;> try contradiction
    obtain ⟨_, get, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    unfold Modules.lookupIn at get
    exact impossible get

private theorem source_path (lex : Lexical sc q (.decl r d) c)
    {m : Modules.ModId} {f : Modules.FileId} (src : declSource sc.p r d = some (m, f)) :
    resolveFn sc.pr sc.p sc.m sc.f q = some (.decl m d.name) := by
  obtain ⟨classes, admits, path, _⟩ := lex
  have kind : d.kind = .func := by
    rw [targetClasses] at classes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at admits
    rcases admits with rfl | rfl <;> cases k : d.kind <;> rw [k] at classes <;>
      simp [kindClasses] at classes ⊢
  have found := path.resolve_right (no_value_function (sc := sc) kind)
  cases r with
  | prel => contradiction
  | decl home name =>
    rw [declSource] at src
    obtain ⟨_, get, eq⟩ := Option.map_eq_some_iff.mp src
    cases eq
    obtain ⟨_, _, test⟩ := List.any_eq_true.mp (List.find?_some get)
    obtain ⟨hn, hd⟩ := Bool.and_eq_true_iff.mp test
    have names : d.name = name := (of_decide_eq_true hd) ▸ eq_of_beq hn
    rw [resolveFn, found, names]

private theorem prelude_row (classes : c ∈ prelClasses sc.pr sc.l3 n)
    (admits : c ∈ [DeclClass.function, .fnParam]) :
    sc.pr.prel.any (fun x => x.1 == n && x.2 == .callable) = true := by
  unfold prelClasses at classes
  rcases List.mem_append.mp classes with base | extra
  · obtain ⟨⟨s, dom⟩, hs, out⟩ := List.mem_filterMap.mp base
    obtain ⟨mem, eq⟩ := List.mem_filter.mp hs
    cases dom with
    | callable => exact List.any_eq_true.mpr ⟨_, mem, Bool.and_eq_true_iff.mpr ⟨eq, rfl⟩⟩
    | value => cases out; simp at admits
    | typeName =>
      dsimp only at out
      split at out <;> cases out
      simp at admits
  · obtain ⟨⟨s, cl⟩, hs, rfl⟩ := List.mem_map.mp extra
    have cond := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, and_assoc] at cond
    have dom := cond.2.1
    change cl ∈ [DeclClass.function, .fnParam] at admits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at admits
    rcases admits with rfl | rfl <;> cases dom

private theorem prelude_path {md : Domain} (lex : Lexical sc q (.prelude n md) c) :
    resolveFn sc.pr sc.p sc.m sc.f q = some (.prel n) := by
  obtain ⟨classes, admits, path, first⟩ := lex
  unfold resolveFn
  rcases path with call | value
  · rw [call]
  have row := prelude_row (sc := sc) classes admits
  unfold resolvePath at value first ⊢
  split at value
  · rename_i here
    rw [ite_eq_left here] at first ⊢
    unfold resolveName at value first ⊢
    split at value
    · split at value
      · rename_i t hit
        split at value <;> cases value
        simp only [Modules.aliasTarget] at hit
        repeat' split at hit
        all_goals cases hit
      · contradiction
    · rename_i noAlias
      simp only [noAlias] at first ⊢
      split at value
      · cases value
      · split at value <;> cases value
        cases hit : (Modules.visibleDecls sc.p sc.m sc.f).find?
            (fun x => x.name == q.comps.getLast?.getD "" && x.kind.domain == .callable) with
        | some d =>
          have func := (Bool.and_eq_true_iff.mp (List.find?_some hit)).2
          have kind := GeneratedProof.func_of_beq func
          have bad := first (.decl sc.m (q.comps.getLast?.getD "")) d (by rw [hit]) kind
          cases bad
        | none => simp only [ite_eq_left row]
  · split at value <;> try contradiction
    split at value <;> try contradiction
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp value
    cases eq

/-- Direct source and prelude cases of the scoped callee lookup. -/
def DirectPath (sc : NameScope) (q : Modules.Path) : Option CalleeIs → Prop
  | some (.source m _ d) => resolveFn sc.pr sc.p sc.m sc.f q = some (.decl m d.name)
  | some (.prelude name) => resolveFn sc.pr sc.p sc.m sc.f q = some (.prel name)
  | _ => True

theorem direct_path (sc : NameScope) (pt : Point) (call : Modules.CallW) :
    DirectPath sc call.callee (Id.run ((resolveCalleeIn sc pt call).run {})).1 := by
  simp only [resolveCalleeIn]
  split
  · split
    · split <;> trivial
    all_goals first | exact True.intro | split <;> exact True.intro
  · split
    · split
      · trivial
      · split <;> trivial
      all_goals first | exact True.intro | split <;> exact True.intro
    · split
      · split <;> exact True.intro
      · rename_i hl
        split
        · rename_i src
          exact source_path (lexical (get := hl) rfl rfl) src
        · trivial
      · rename_i hl
        exact prelude_path (lexical (get := hl) rfl rfl)
      · trivial
      · repeat' split
        all_goals exact True.intro

end Kernel.L3.ViewProof
