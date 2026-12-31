module

public import Whitefoot.TypeProof.FullTypes
public import Whitefoot.TypeProof.PartTypes
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.ModuleReports
public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.SelectedItems
public import Whitefoot.TypeProof.SelectedNames

/-! # Paths of the direct calls in the typed view

A lexical lookup searches both callables and values. The record reader
searches only callables. A declaration contributes its own classes. A
prelude name can contribute classes from more than one row.
-/

@[expose] public section


namespace Kernel.L3.ViewProof

open Modules (DeclRef DeclView Domain resolveName resolvePath resolveFn)

variable {sc : NameScope} {q : Modules.Path} {r : DeclRef} {d : DeclView}
  {u : NameUse} {t : Modules.Target} {c : DeclClass} {n : String}

private theorem single_path (single : q.single? = some n) (sc : NameScope) (dom : Domain) :
    resolvePath sc.pr sc.p sc.m sc.f dom q = resolveName sc.pr sc.p sc.m sc.f dom n := by
  have here : (q.root == .here) = true := by
    obtain ⟨root, comps⟩ := q
    cases root <;> first | rfl | cases single
  rw [resolvePath, ite_eq_left here, single]
  rfl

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

/-- What a successful lexical lookup of a function's name found: its class,
the record's own resolution that gives it, and that a source function found
in the callables is the target itself. -/
def Lexical (sc : NameScope) (q : Modules.Path) (t : Modules.Target) (c : DeclClass) : Prop :=
  c ∈ targetClasses sc.pr sc.l3 t ∧ c ∈ [DeclClass.function, .fnParam] ∧
  (resolvePath sc.pr sc.p sc.m sc.f .callable q = some t ∨
    resolvePath sc.pr sc.p sc.m sc.f .value q = some t) ∧
  ∀ r d, resolvePath sc.pr sc.p sc.m sc.f .callable q = some (.decl r d) →
    d.kind = .func → t = .decl r d

theorem lexical (dom : u.domain = .lexical) (adm : u.admits = [.function, .fnParam])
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

theorem no_value_function (kind : d.kind = .func)
    (hit : resolvePath sc.pr sc.p sc.m sc.f .value q = some (.decl r d)) : False := by
  have impossible {ds : List DeclView} {name : String}
      (get : ds.find? (fun x => x.name == name && x.kind.domain == .value) = some d) : False := by
    have test := List.find?_some get
    have bad := (Bool.and_eq_true_iff.mp test).2
    rw [kind] at bad
    cases bad
  unfold resolvePath at hit
  split at hit
  · obtain ⟨name, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    unfold resolveName at hit
    split at hit
    · split at hit
      · split at hit
        · rename_i domains
          cases hit
          rw [Modules.Target.domains, kind] at domains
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
    have hit := List.find?_some get
    obtain ⟨decl, _, test⟩ := List.any_eq_true.mp hit
    obtain ⟨hn, hd⟩ := Bool.and_eq_true_iff.mp test
    have same : decl = d := of_decide_eq_true hd
    have names : d.name = name := same ▸ eq_of_beq hn
    rw [resolveFn, found, names]

theorem prelude_row (classes : c ∈ prelClasses sc.pr sc.l3 n)
    (admits : c ∈ [DeclClass.function, .fnParam]) :
    sc.pr.prel.any (fun x => x.1 == n && x.2 == .callable) = true := by
  unfold prelClasses at classes
  rcases List.mem_append.mp classes with base | extra
  · obtain ⟨⟨s, dom⟩, hs, out⟩ := List.mem_filterMap.mp base
    obtain ⟨mem, eq⟩ := List.mem_filter.mp hs
    cases dom with
    | callable => exact List.any_eq_true.mpr ⟨_, mem, Bool.and_eq_true_iff.mpr ⟨eq, rfl⟩⟩
    | value => cases out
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
    obtain ⟨name, single, value⟩ := Option.bind_eq_some_iff.mp value
    rw [single, Option.bind_some] at first ⊢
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
            (fun x => x.name == n && x.kind.domain == .callable) with
        | some d =>
          have test := List.find?_some hit
          have func := (Bool.and_eq_true_iff.mp test).2
          have kind : d.kind = .func := by
            cases h : d.kind <;> rw [h] at func <;> first | rfl | cases func
          have bad := first (.decl sc.m n) d (by rw [hit]) kind
          cases bad
        | none => simp only [ite_eq_left row]
  · split at value <;> try contradiction
    split at value <;> try contradiction
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp value
    cases eq

/-- For a member, keep the lookup of the interface to recover its
declaration checks in the module where it was written. -/
def DirectPath (sc : NameScope) (q : Modules.Path) : Option CalleeIs → Prop
  | some (.source m _ d) => resolveFn sc.pr sc.p sc.m sc.f q = some (.decl m d.name)
  | some (.prelude name) => resolveFn sc.pr sc.p sc.m sc.f q = some (.prel name)
  | some (.member ref iface _) => ∃ use : NameUse, use.path = q ∧ use.domain = .nominal ∧
      ∃ cls, lookup sc use = .ok (.target (.decl ref iface) cls)
  | _ => True

/-- The callee does not depend on the inventory or on the bindings a typing
context adds to its scope. -/
theorem calleeOf_eq (cx : TCtx) (pt : Point) (c : Modules.CallW) :
    calleeOf cx.sc pt c = (Id.run ((resolveCallee cx pt c).run {})).1 := by
  obtain ⟨sc, inv, bounds, locals⟩ := cx
  rfl

private theorem construct_path (sc : NameScope) (pt : Point) (call : Modules.CallW) :
    DirectPath sc call.callee
      (match typeCallee sc pt call.callee call.member call.site with
       | .ok found => found
       | .error _ => none) := by
  unfold typeCallee
  cases hl : lookup sc (typeCalleeUse call.callee pt call.member call.site) with
  | error => exact True.intro
  | ok x =>
    cases hm : call.member with
    | none =>
      cases x with
      | «local» => exact True.intro
      | target t cls =>
        cases t with
        | prelude name =>
          cases cls <;> first | exact True.intro | (dsimp only; split <;> exact True.intro)
        | _ => cases cls <;> exact True.intro
    | some v =>
      cases x with
      | «local» => exact True.intro
      | target t cls =>
        cases t with
        | decl ref iface =>
          dsimp only
          by_cases kind : (iface.kind == .interface) = true
          · rw [ite_eq_left kind]
            exact ⟨_, rfl, by rw [typeCalleeUse, hm]; rfl, cls, hl⟩
          · rw [ite_eq_right kind]
            exact True.intro
        | _ => exact True.intro

theorem direct_path (sc : NameScope) (pt : Point) (call : Modules.CallW) :
    DirectPath sc call.callee (calleeOf sc pt call) := by
  unfold calleeOf resolveCallee
  dsimp only
  split
  · have path := construct_path sc pt call
    split
    · rename_i hit
      rw [hit] at path
      exact path
    · split <;> exact True.intro
  · split
    · split <;> exact True.intro
    · rename_i hl
      split
      · rename_i src
        exact source_path (lexical (get := hl) rfl rfl) src
      · exact True.intro
    · rename_i hl
      exact prelude_path (lexical (get := hl) rfl rfl)
    · exact True.intro
    · repeat' split
      all_goals exact True.intro

/-! ## The ordinal of a member call -/

def MemberAt (iface : DeclView) (name : String) : Prop :=
  ∀ (j : Nat) mem, (iface.members[j]? = some mem ∧ mem.name = name) ↔
    (Modules.indexed iface.members).find? (·.2.name == name) = some (j, mem)

private theorem no_earlier_member (clean : groupFaults sc d = [])
    {i j : Nat} {a b : Modules.MemberView}
    (fst : d.members[i]? = some a) (snd : d.members[j]? = some b)
    (same : a.name = b.name) : ¬ i < j := by
  intro lt
  have earlier : a ∈ d.members.take j := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp fst
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp
  have duplicate : (d.members.take j).any (·.name == b.name) = true :=
    List.any_eq_true.mpr ⟨a, earlier, beq_iff_eq.mpr same⟩
  unfold groupFaults at clean
  have members := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1).2
  have missing := List.filterMap_eq_nil_iff.mp members (j, b) (indexed_iff.mpr snd)
  simp [duplicate] at missing

private theorem unique_member (clean : groupFaults sc d = []) (name : String) :
    MemberAt d name := by
  intro j mem
  constructor
  · rintro ⟨get, eq⟩
    cases hit : (Modules.indexed d.members).find? (·.2.name == name) with
    | none =>
      have miss := List.find?_eq_none.mp hit (j, mem) (indexed_iff.mpr get)
      simp [eq] at miss
    | some pair =>
      obtain ⟨k, other⟩ := pair
      have row := List.mem_of_find?_eq_some hit
      have pos := indexed_iff.mp row
      have test := List.find?_some hit
      have same : mem.name = other.name := eq.trans (eq_of_beq test).symm
      have left := no_earlier_member clean get pos same
      have right := no_earlier_member clean pos get same.symm
      have index : k = j := by omega
      subst k
      cases Option.some.inj (pos.symm.trans get)
      rfl
  · intro hit
    have test := List.find?_some hit
    have row := List.mem_of_find?_eq_some hit
    exact ⟨indexed_iff.mp row, eq_of_beq test⟩

/-- A written member call can select an interface in a different module.
Use FN-3 there to justify the first matching member in the template. -/
theorem member_at {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {fn : DeclRef} {k : Nat} {call : Modules.CallW}
    (src : SourceFormat p) (args : ArgumentsPass pr l3 p) (scope : ScopeOf pr l3 p fn sc)
    (written : (k, call) ∈ sc.d.writtenCalls)
    (resolved : calleeOf sc (some k) call = some (.member r d n)) :
    MemberAt d n := by
  have path := direct_path sc (some k) call
  rw [resolved, DirectPath] at path
  obtain ⟨use, eq, dom, cls, lookupOk⟩ := path
  have decl := (PartTypes.target_source dom lookupOk).1
  obtain ⟨m, hm, f, caller, hd, _, _, rfl⟩ := scope
  have record : f ∈ p.recordsOf m ∧ caller ∈ (p.view f).decls := by
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp hd
    obtain ⟨b, hb, pair⟩ := List.mem_map.mp hmap
    cases pair
    exact ⟨hg, hb⟩
  cases bound : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, bound] at hm
  | ok unit =>
    simp only [Modules.Program.unitModules, bound] at hm
    have v : Selection.InUnit unit (NameScope.of pr l3 p m f caller) :=
      ⟨bound, hm, record.1, record.2⟩
    have home := v.declaration (use := use) (.inr (by rw [eq]; exact Selection.written_callee written))
      lookupOk
    obtain ⟨dst, found⟩ := Resolution.declared_scope src record.1 decl
    obtain ⟨⟨owner, file⟩, loc, _⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨sel, record, member⟩ := Selection.source loc home
    have selected : owner ∈ p.unitModules := by
      simp only [Modules.Program.unitModules, bound]
      exact sel
    have checked := (args owner selected).2.2 file d
      (List.mem_flatMap.mpr ⟨file, record, List.mem_map.mpr ⟨d, member, rfl⟩⟩)
    exact unique_member (noTypingOrGroups checked.2.2).2 n

end Kernel.L3.ViewProof
