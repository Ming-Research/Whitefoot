import Whitefoot.TypeProof.Interfaces
import Whitefoot.TypeProof.ExpansionFuel

/-! # The declaration readers on a module's restricted input

A scope of the restricted program differs from the original's only in its
program (`onto`). At a declaration the input keeps (`Kept`), the shared
lookup statement (`Lookups`) makes every lookup the readers make agree, and
every declaration such a lookup finds is again kept (`Reached`). Each reader
below then reads the same in both programs at one depth; the depths the
readers are given differ, and `ExpansionFuel` shows that a deeper read
changes nothing past the program's bound. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView Generic)

/-- A scope read in another program. -/
def onto (q : Modules.Program) (sc : NameScope) : NameScope := { sc with p := q }

section Fields
variable (q : Modules.Program) (sc : NameScope)
theorem onto_pr : (onto q sc).pr = sc.pr := rfl
theorem onto_l3 : (onto q sc).l3 = sc.l3 := rfl
theorem onto_p : (onto q sc).p = q := rfl
theorem onto_m : (onto q sc).m = sc.m := rfl
theorem onto_f : (onto q sc).f = sc.f := rfl
theorem onto_d : (onto q sc).d = sc.d := rfl
end Fields

/-! ## The restricted program's metadata -/

theorem readStd (p : Modules.Program) (m : ModId) : (read p m).program.stdRoot = p.stdRoot :=
  EntryChange.stdEq p []

theorem graphRows (p : Modules.Program) (es : List Modules.EntryDecl) :
    ((Modules.withEntries p es).graphs.map fun g => g.2.rows.length) =
      p.graphs.map fun g => g.2.rows.length := by
  cases hm : p.main with
  | bundle rs => simp [Modules.withEntries, hm]
  | graph r =>
    simp only [Modules.withEntries, hm, List.map_map]
    apply List.map_congr_left
    intro x _
    by_cases h : x.1 = r <;> simp [h]

/-- CONST-2's depth is the same for a module's input and the program. -/
theorem depthEq (p : Modules.Program) (m : ModId) :
    interfaceDepth (read p m).program = interfaceDepth p := by
  unfold interfaceDepth
  rw [show (read p m).program.graphs = (Modules.withEntries p []).graphs from rfl, graphRows]

/-! ## Kept declarations -/

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- A scope of the original program at a declaration the input keeps. -/
def Kept (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (sc : NameScope) : Prop :=
  ∃ n f d, retained p m n f d ∧ sc = NameScope.of pr l3 p n f d

/-- A scope that reads the original program. -/
def InProgram (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop :=
  sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p

/-- A declaration the restricted program finds in the same record as the
original, a record the input keeps. -/
def Reached (p : Modules.Program) (m : ModId) (r : DeclRef) (d : DeclView) : Prop :=
  declSource (read p m).program r d = declSource p r d ∧
  ∀ n f, declSource p r d = some (n, f) → retained p m n f d

section KeptFields
variable {sc : NameScope} (h : Kept pr l3 p m sc)
include h
theorem Kept.pr_eq : sc.pr = pr := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.l3_eq : sc.l3 = l3 := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.p_eq : sc.p = p := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.ret : retained p m sc.m sc.f sc.d := by obtain ⟨_, _, _, r, rfl⟩ := h; exact r
theorem Kept.prog : InProgram pr l3 p sc := ⟨h.pr_eq, h.l3_eq, h.p_eq⟩
end KeptFields

private theorem mem_insertBy {α : Type} {lt : α → α → Bool} {x a : α} :
    ∀ {l : List α}, x ∈ Modules.insertBy lt a l → x = a ∨ x ∈ l
  | [], h => by simp [Modules.insertBy] at h; exact .inl h
  | y :: ys, h => by
    unfold Modules.insertBy at h
    split at h
    · rcases List.mem_cons.mp h with e | t
      · exact .inr (List.mem_cons.mpr (.inl e))
      · rcases mem_insertBy t with e | t'
        · exact .inl e
        · exact .inr (List.mem_cons_of_mem _ t')
    · rcases List.mem_cons.mp h with e | t
      · exact .inl e
      · exact .inr t

private theorem mem_sortBy {α : Type} {lt : α → α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ Modules.sortBy lt l → x ∈ l
  | [], h => by simp [Modules.sortBy] at h
  | a :: l, h => by
    simp only [Modules.sortBy, List.foldr_cons] at h
    rcases mem_insertBy h with e | t
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (mem_sortBy t)

/-- A module program's interface record comes first among its records. -/
theorem interface_head {n : ModId} {f : FileId} (nb : p.isBundleModule n = false)
    (mem : f ∈ p.recordsOf n) (iface : Modules.isInterface f = true) :
    ∃ rest, p.recordsOf n = f :: rest := by
  unfold Modules.Program.recordsOf at mem ⊢
  simp only [nb, Bool.false_eq_true, ↓reduceIte] at mem ⊢
  rcases List.mem_append.mp mem with h | h
  · split at h
    · rename_i has
      obtain rfl := List.mem_singleton.mp h
      rw [if_pos has]
      exact ⟨_, rfl⟩
    · simp at h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    have named : s ∈ (p.host.files.filter (·.1 == n.dir)).map (·.2) :=
      (List.mem_filter.mp (mem_sortBy hs)).1
    have spelled : s = "module.wfm" := by simpa [Modules.isInterface] using iface
    subst spelled
    have has : ((p.host.files.filter (·.1 == n.dir)).map (·.2)).contains "module.wfm" = true :=
      List.contains_iff_mem.mpr named
    rw [if_pos has]
    exact ⟨_, rfl⟩

/-- The record that declares a kept declaration is kept with it. -/
theorem retained_source {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {n' f'}
    (src : declSource p (.decl n d.name) d = some (n', f')) : retained p m n' f' d := by
  unfold declSource at src
  obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp src
  have eq' : (n, g) = (n', f') := eq
  have e1 : n = n' := (Prod.mk.inj eq').1
  have e2 : g = f' := (Prod.mk.inj eq').2
  rw [← e1, ← e2]
  have mem := List.mem_of_find?_eq_some hg
  have found := List.find?_some hg
  have hp : ((p.view g).decls.any fun x => x.name == d.name && decide (x = d)) = true := found
  obtain ⟨d', hd', same⟩ := List.any_eq_true.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at same
  have hd : d ∈ (p.view g).decls := same.2 ▸ hd'
  have own : (g, d) ∈ moduleDecls p n :=
    List.mem_flatMap.mpr ⟨g, mem, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  rcases h with ⟨rfl, _⟩ | ⟨hi, hf⟩
  · exact .inl ⟨rfl, own⟩
  · refine .inr ⟨hi, ?_⟩
    unfold interfaceDecls at hf ⊢
    cases hb : p.isBundleModule n with
    | true =>
      refine List.mem_filter.mpr ⟨?_, by simp [hb]⟩
      unfold Modules.inventory
      exact List.mem_filter.mpr ⟨own, by simp [hb]⟩
    | false =>
      obtain ⟨inv, pick⟩ := List.mem_filter.mp hf
      have iface : Modules.isInterface f = true := by simpa [hb] using pick
      have fromOwn : (f, d) ∈ moduleDecls p n := by
        unfold Modules.inventory at inv
        exact (List.mem_filter.mp inv).1
      obtain ⟨f0, hf0, hin⟩ := List.mem_flatMap.mp fromOwn
      obtain ⟨d0, hd0, e⟩ := List.mem_map.mp hin
      simp only [Prod.mk.injEq] at e
      obtain ⟨ef, ed⟩ := e
      rw [ef] at hf0
      rw [ef, ed] at hd0
      have hpred : ((p.view f).decls.any fun x => x.name == d.name && decide (x = d)) = true :=
        List.any_eq_true.mpr ⟨d, hd0, by simp⟩
      obtain ⟨rest, shape⟩ := interface_head hb hf0 iface
      rw [shape] at hg
      simp only [List.find?_cons] at hg
      split at hg
      · cases hg
        simpa only [hb] using hf
      · rename_i miss
        simp [hpred] at miss

/-! ## Lookups, scopes and groups -/

variable (look : Lookups pr l3 p m)
include look

/-- A kept declaration is reached from its own reference. -/
theorem start_reached {n f} {d : DeclView} (h : retained p m n f d) : Reached p m (.decl n d.name) d :=
  ⟨(look.names n f d h).2.2.1, fun _ _ src => retained_source h src⟩

omit look in
/-- A name written alone is covered in every record. -/
theorem single_covered {f : FileId} {r : Modules.RecordView} {u : NameUse}
    (h : u.path.single?.isSome = true) : SourceRecord.roleCovered f r u = true := by
  unfold SourceRecord.roleCovered
  apply List.all_eq_true.mpr
  intro dom _
  unfold SourceRecord.covered
  rw [h]
  rfl

theorem lookup_onto {sc : NameScope} (h : Kept pr l3 p m sc) {u : NameUse}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) u = true) :
    Kernel.lookup (onto (read p m).program sc) u = Kernel.lookup sc u := by
  obtain ⟨n, f, d, ret, rfl⟩ := h
  exact (look.names n f d ret).2.2.2.2 u cov

theorem target_reached {sc : NameScope} (h : Kept pr l3 p m sc) {u : NameUse}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) u = true) {r : DeclRef} {d : DeclView}
    {cls : DeclClass} (found : Kernel.lookup sc u = .ok (.target (.decl r d) cls)) : Reached p m r d := by
  obtain ⟨n, f, e, ret, rfl⟩ := h
  exact look.targets n f e ret u cov r d cls found

omit look in
theorem scopeOf_onto {sc : NameScope} (hp : sc.p = p) {r : DeclRef} {d : DeclView} (h : Reached p m r d) :
    Kernel.scopeOf (onto (read p m).program sc) r d =
      (Kernel.scopeOf sc r d).map (onto (read p m).program) := by
  have e : declSource (onto (read p m).program sc).p r d = declSource sc.p r d := by
    rw [hp]
    exact h.1
  unfold Kernel.scopeOf
  rw [e]
  cases declSource sc.p r d with
  | none => rfl
  | some x => cases x; rfl

omit look in
theorem Reached.kept {sc : NameScope} (hp : InProgram pr l3 p sc) {r : DeclRef} {d : DeclView}
    (h : Reached p m r d) {src : NameScope} (loc : Kernel.scopeOf sc r d = some src) :
    Kept pr l3 p m src := by
  obtain ⟨⟨n, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp loc
  obtain ⟨e1, e2, e3⟩ := hp
  refine ⟨n, f, d, h.2 n f (e3 ▸ found), ?_⟩
  simp only [e1, e2, e3]

omit look in
private theorem group_found {sc : NameScope} {pt : Point} {site : Modules.Site} {q : Modules.Path}
    {t : GroupTarget} (found : groupTarget sc pt site q = some t) :
    ∃ r d cls, Kernel.lookup sc (groupUse q pt site) = .ok (.target (.decl r d) cls) ∧
      (t = .binding r d ∨ t = .iface r d) := by
  unfold groupTarget at found
  revert found
  cases hl : Kernel.lookup sc (groupUse q pt site) with
  | error => intro found; cases found
  | ok x =>
    cases x with
    | «local» => intro found; cases found
    | target tgt cls =>
      cases tgt with
      | decl r d =>
        intro found
        refine ⟨r, d, cls, rfl, ?_⟩
        dsimp only at found
        by_cases kb : (d.kind == .binding) = true
        · rw [if_pos kb] at found
          cases found
          exact .inl rfl
        · by_cases ki : (d.kind == .interface) = true
          · rw [if_neg kb, if_pos ki] at found
            cases found
            exact .inr rfl
          · rw [if_neg kb, if_neg ki] at found
            cases found
      | _ => intro found; cases found

theorem groupTarget_onto {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point} {site : Modules.Site}
    {q : Modules.Path} (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q pt site) = true) :
    groupTarget (onto (read p m).program sc) pt site q = groupTarget sc pt site q := by
  simp only [groupTarget, lookup_onto look h cov]

theorem groupTarget_binding {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point} {site : Modules.Site}
    {q : Modules.Path} (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q pt site) = true)
    {r : DeclRef} {b : DeclView} (found : groupTarget sc pt site q = some (.binding r b)) :
    Reached p m r b := by
  obtain ⟨r', d, cls, hl, which⟩ := group_found found
  rcases which with e | e <;> cases e
  exact target_reached look h cov hl

theorem groupTarget_iface {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point} {site : Modules.Site}
    {q : Modules.Path} (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q pt site) = true)
    {r : DeclRef} {i : DeclView} (found : groupTarget sc pt site q = some (.iface r i)) :
    Reached p m r i := by
  obtain ⟨r', d, cls, hl, which⟩ := group_found found
  rcases which with e | e <;> cases e
  exact target_reached look h cov hl

/-- A group introduction finds the same interface, in a kept scope. -/
theorem groupScope_onto {sc : NameScope} (h : Kept pr l3 p m sc) {g : Generic}
    (hg : g ∈ sc.d.header.generics) :
    groupScope (onto (read p m).program sc) g =
      (groupScope sc g).map fun a => (a.1, onto (read p m).program a.2) := by
  have ret := h.ret
  unfold groupScope
  cases hgr : g.group with
  | none => rfl
  | some path =>
    obtain ⟨same, found⟩ := look.paths sc.m sc.f sc.d ret g hg path hgr
    dsimp only
    rw [onto_pr, onto_p, onto_m, onto_f, h.pr_eq, h.p_eq, same]
    cases hr : Modules.resolvePath pr p sc.m sc.f .typeName path with
    | none => rfl
    | some t =>
      cases t with
      | decl r i =>
        dsimp only
        rw [scopeOf_onto h.p_eq (found r i hr)]
        cases i.kind == .interface <;> cases Kernel.scopeOf sc r i <;> rfl
      | _ => rfl

theorem groupScope_kept {sc : NameScope} (h : Kept pr l3 p m sc) {g : Generic}
    (hg : g ∈ sc.d.header.generics) {a : DeclRef × NameScope} (found : groupScope sc g = some a) :
    Kept pr l3 p m a.2 := by
  have ret := h.ret
  revert found
  unfold groupScope
  cases hgr : g.group with
  | none => intro found; cases found
  | some path =>
    obtain ⟨_, reach⟩ := look.paths sc.m sc.f sc.d ret g hg path hgr
    dsimp only
    rw [h.pr_eq, h.p_eq]
    cases hr : Modules.resolvePath pr p sc.m sc.f .typeName path with
    | none => intro found; cases found
    | some t =>
      cases t with
      | decl r i =>
        dsimp only
        split
        · cases loc : Kernel.scopeOf sc r i with
          | none => intro found; cases found
          | some src =>
            intro found
            cases found
            exact Reached.kept h.prog (reach r i hr) loc
        · intro found; cases found
      | _ => intro found; cases found

omit look in
private theorem indexed_mem {α : Type} {l : List α} {i : Nat} {a : α}
    (h : (i, a) ∈ Modules.indexed l) : a ∈ l :=
  (List.of_mem_zip h).2

theorem introductions_onto {sc : NameScope} (h : Kept pr l3 p m sc) (r : DeclRef) :
    introductions (onto (read p m).program sc) r = introductions sc r := by
  unfold introductions
  rw [onto_d]
  apply List.filter_congr
  intro x hx
  obtain ⟨k, g⟩ := x
  simp only [groupScope_onto look h (indexed_mem hx), Option.map_map, Function.comp_def]

theorem introductionOf_onto {sc : NameScope} (h : Kept pr l3 p m sc) (r : DeclRef) (items : List Modules.TyW) :
    introductionOf (onto (read p m).program sc) r items = introductionOf sc r items := by
  simp only [introductionOf, introductions_onto look h]

/-! ## Named consts -/

theorem constValue_onto {sc : NameScope} (hp : InProgram pr l3 p sc) :
    ∀ n r d, Reached p m r d →
      namedConstValue (onto (read p m).program sc) n r d = namedConstValue sc n r d := by
  intro n
  induction n with
  | zero => intro r d _; rfl
  | succ n ih =>
    intro r d h
    simp only [namedConstValue]
    rw [scopeOf_onto hp.2.2 h]
    cases (d.kind == .constDecl) with
    | false => rfl
    | true =>
      cases writtenIntTy d.constTy with
      | none => rfl
      | some t =>
        cases loc : Kernel.scopeOf sc r d with
        | none => rfl
        | some dsc =>
          have kept := h.kept hp loc
          simp only [Option.map_some]
          cases d.cvalue with
          | nil => rfl
          | cons tok rest =>
            cases rest with
            | cons _ _ => cases tok <;> rfl
            | nil =>
              cases tok with
              | ident x =>
                have cov : SourceRecord.roleCovered dsc.f (p.view dsc.f) (cvalueIdentUse x d.site) = true :=
                  single_covered rfl
                simp only [lookup_onto look kept cov]
                cases hl : Kernel.lookup dsc (cvalueIdentUse x d.site) with
                | error => rfl
                | ok found =>
                  cases found with
                  | «local» => rfl
                  | target tgt cls =>
                    cases tgt with
                    | decl r' d' => simp only [ih r' d' (target_reached look kept cov hl)]
                    | _ => rfl
              | _ => rfl

/-- CONST-2 gives a reached const the same value in both programs, although
the two programs give the reader different depths. -/
theorem constInt_onto {sc : NameScope} (hp : InProgram pr l3 p sc) {r : DeclRef} {d : DeclView}
    (h : Reached p m r d) :
    namedConstInt (onto (read p m).program sc) r d = namedConstInt sc r d := by
  unfold namedConstInt
  have a := ExpansionFuel.const_settled (onto (read p m).program sc)
    (n := max (FullArguments.bound (read p m).program) (FullArguments.bound p) + 1)
    (Nat.lt_succ_of_le (Nat.le_max_left _ _)) r d
  have b := ExpansionFuel.const_settled sc
    (n := max (FullArguments.bound (read p m).program) (FullArguments.bound p) + 1)
    (by rw [hp.2.2]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)) r d
  rw [← a, ← b, constValue_onto look hp _ r d h]

theorem cTerm_onto {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site) (c : Modules.CTerm) :
    elabCTerm (onto (read p m).program sc) pt site c = elabCTerm sc pt site c := by
  cases c with
  | num => rfl
  | name s =>
    have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (constNameUse s pt site) = true :=
      single_covered rfl
    simp only [elabCTerm, lookup_onto look h cov]
    cases hl : Kernel.lookup sc (constNameUse s pt site) with
    | error => rfl
    | ok found =>
      cases found with
      | «local» => rfl
      | target tgt cls =>
        cases tgt with
        | decl r d => simp only [constInt_onto look h.prog (target_reached look h cov hl)]
        | _ => rfl

theorem const_onto {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site) (c : Modules.ConstW) :
    elabConst (onto (read p m).program sc) pt site c = elabConst sc pt site c := by
  simp only [elabConst, cTerm_onto look h]

/-- The first conjunct of `Expansions.scopes`. -/
theorem scopes_const {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    namedConstInt (NameScope.of pr l3 (read p m).program n f d) (.decl n d.name) d =
      namedConstInt (NameScope.of pr l3 p n f d) (.decl n d.name) d :=
  constInt_onto look (sc := NameScope.of pr l3 p n f d) ⟨rfl, rfl, rfl⟩ (start_reached look h)

/-! ## Records of kept declarations -/

omit look in
theorem decl_record {q : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls q n) : f ∈ q.recordsOf n ∧ d ∈ (q.view f).decls := by
  obtain ⟨g, hg, hin⟩ := List.mem_flatMap.mp h
  obtain ⟨d', hd', e⟩ := List.mem_map.mp hin
  cases e
  exact ⟨hg, hd'⟩

omit look in
theorem interface_decl {q : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ interfaceDecls q n) : (f, d) ∈ moduleDecls q n := by
  unfold interfaceDecls at h
  have inv := (List.mem_filter.mp h).1
  unfold Modules.inventory at inv
  exact (List.mem_filter.mp inv).1

omit look in
theorem retained_decl {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    (f, d) ∈ moduleDecls p n := by
  rcases h with ⟨_, own⟩ | ⟨_, hf⟩
  · exact own
  · exact interface_decl hf

/-- A kept declaration is also a declaration of the restricted program. -/
theorem restricted_decl {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    (f, d) ∈ moduleDecls (read p m).program n := by
  rcases h with ⟨rfl, own⟩ | ⟨hi, hf⟩
  · rw [look.own]
    exact own
  · rw [← (look.foreign n hi).2] at hf
    exact interface_decl hf

omit look in
theorem kept_paths (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    SourceRecord.paths sc.f (p.view sc.f) sc.d = true :=
  fmt.paths sc.f sc.d (decl_record (retained_decl h.ret)).2

omit look in
/-- A binding's written arguments and its interface path are covered. -/
theorem kept_args (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {target : Modules.Path} {args : List Modules.TyW} (hb : sc.d.bindsTo = some (target, args)) :
    (∀ w ∈ args, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true) ∧
      SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse target none default) = true := by
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  have items := hp.1.1.1.1.1.1.1.1
  have binds := hp.1.1.1.1.1.1.1.2
  refine ⟨fun w hw => ?_, ?_⟩
  · have mem : ((none : Point), w, sc.d.site) ∈ rawItems sc.d := by
      simp [rawItems, nonInitializerItems, hb, hw]
    exact List.all_eq_true.mp items _ mem
  · rw [hb] at binds
    exact binds

omit look in
/-- Nominal uses of one path are covered alike, whatever they admit. -/
theorem nominal_covered {f : FileId} {r : Modules.RecordView} {u v : NameUse}
    (hu : u.domain = .nominal) (hv : v.domain = .nominal) (same : u.path = v.path)
    (h : SourceRecord.roleCovered f r u = true) : SourceRecord.roleCovered f r v = true := by
  unfold SourceRecord.roleCovered at h ⊢
  rw [hu] at h
  rw [hv, ← same]
  exact h

omit look in
theorem head_covered {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k : Nat}
    {rest : Modules.TyW} (cov : SourceRecord.tokensCovered f r (.name q k :: rest) = true)
    (pt : Point) (s : Modules.Site) : SourceRecord.roleCovered f r (groupUse q pt s) = true := by
  have head : SourceRecord.roleCovered f r (typeNameUse q none default) = true :=
    List.all_eq_true.mp cov (.name q k) List.mem_cons_self
  exact nominal_covered rfl rfl rfl head

/-! ## Expanded parameters -/

omit look in
/-- The name of a function parameter, the one part of an expanded
parameter that reads no elaborated type. -/
def paramName : XParam → Option String
  | .fn n _ => some n
  | _ => none

/-- A kept scope expands its own header to parameters of the same kinds and
function names. Only const parameter types are elaborated, in the scope. -/
theorem params_onto {sc : NameScope} (h : Kept pr l3 p m sc) {gs : List Generic}
    (sub : ∀ g ∈ gs, g ∈ sc.d.header.generics) :
    (expandParams (onto (read p m).program sc) gs).map paramName = (expandParams sc gs).map paramName := by
  unfold expandParams
  have mem : ∀ x ∈ Modules.indexed gs, x.2 ∈ sc.d.header.generics := fun x hx => sub _ (indexed_mem hx)
  generalize Modules.indexed gs = xs at mem ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, g⟩ := x
    have hg : g ∈ sc.d.header.generics := mem _ List.mem_cons_self
    simp only [List.flatMap_cons, List.map_append]
    rw [ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))]
    refine congrArg (· ++ _) ?_
    by_cases hi : (g.kind == "interface") = true
    · simp only [hi, ↓reduceIte]
      rw [groupScope_onto look h hg]
      cases groupScope sc g with
      | none => rfl
      | some a =>
        obtain ⟨r, isc⟩ := a
        simp only [Option.map_some, List.map_append, List.map_map]
        refine congrArg₂ (· ++ ·) ?_ rfl
        apply List.map_congr_left
        intro y _
        obtain ⟨j, b⟩ := y
        simp only [Function.comp_apply, onto_d]
        cases isc.d.header.generics[j]? with
        | none => rfl
        | some hdr => cases Modules.isTypeId b <;> rfl
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : (g.kind == "const") = true
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]

omit look in
private theorem filterMap_names {g : XParam → Option String} (hg : ∀ x, g x = paramName x) :
    ∀ {l₁ l₂ : List XParam}, l₁.map paramName = l₂.map paramName → l₁.filterMap g = l₂.filterMap g
  | [], [], _ => rfl
  | x :: xs, y :: ys, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [List.filterMap_cons, hg, e.1, filterMap_names hg e.2]
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e

theorem fnBinders_onto {sc : NameScope} (h : Kept pr l3 p m sc) :
    fnBinders (onto (read p m).program sc) = fnBinders sc := by
  unfold fnBinders
  exact filterMap_names (fun x => by cases x <;> rfl) (params_onto look h (fun _ hg => hg))

theorem forwardedArgs_onto {sc : NameScope} (h : Kept pr l3 p m sc) (gi : Nat) (g : Generic) :
    forwardedArgs (onto (read p m).program sc) gi g = forwardedArgs sc gi g := by
  unfold forwardedArgs
  rw [fnBinders_onto look h]
  rfl

/-- The receiving interface of a kept binding has as many parameters in
both programs. -/
theorem nominalParams_onto {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path} {pt : Point}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none default) = true) :
    (nominalParams (onto (read p m).program sc) q pt).length = (nominalParams sc q pt).length := by
  have cov' : SourceRecord.roleCovered sc.f (p.view sc.f)
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } = true :=
    nominal_covered rfl rfl rfl cov
  unfold nominalParams
  simp only [lookup_onto look h cov']
  cases hl : Kernel.lookup sc
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } with
  | error => rfl
  | ok x =>
    cases x with
    | «local» => rfl
    | target t cls =>
      cases t with
      | decl r d =>
        have reach := target_reached look h cov' hl
        dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : Kernel.scopeOf sc r d with
        | none => rfl
        | some nsc =>
          have nk := reach.kept h.prog hs
          have nd : nsc.d = d := (FullArguments.source_key hs).1
          have e := params_onto look nk (gs := d.header.generics) (fun g hg => nd ▸ hg)
          have len := congrArg List.length e
          simp only [List.length_map] at len
          exact len
      | _ => rfl

/-! ## Const positions through bindings -/

omit look in
/-- A const step with its binding's scope moved to another program. -/
def stepOnto (q : Modules.Program) : ConstStep → ConstStep
  | .binding t src k => .binding t (onto q src) k
  | s => s

theorem itemSteps_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {it : Modules.TyW} (cov : SourceRecord.tokensCovered sc.f (p.view sc.f) it = true)
    (pt : Point) (tok : Nat) :
    Kernel.constItemSteps (onto (read p m).program sc) pt tok it =
      (Kernel.constItemSteps sc pt tok it).map (stepOnto (read p m).program) := by
  cases it with
  | nil => rfl
  | cons t rest =>
    cases t with
    | prim _ => rfl
    | fnArg _ _ _ => rfl
    | run => rfl
    | const c => cases rest <;> rfl
    | name q k =>
      have hc := head_covered cov pt default
      simp only [Kernel.constItemSteps, groupTarget_onto look h hc]
      cases hg : groupTarget sc pt default q with
      | none => rfl
      | some t =>
        cases t with
        | binding r b =>
          have reach := groupTarget_binding look h hc hg
          dsimp only
          rw [scopeOf_onto h.p_eq reach]
          cases hs : Kernel.scopeOf sc r b with
          | none => cases b.bindsTo <;> rfl
          | some src =>
            have sk := reach.kept h.prog hs
            have sd : src.d = b := (FullArguments.source_key hs).1
            cases hb : b.bindsTo with
            | none => rfl
            | some x =>
              obtain ⟨target, args⟩ := x
              have tcov := (kept_args fmt sk (by rw [sd]; exact hb)).2
              simp only [Option.map_some, nominalParams_onto look sk tcov, List.map_append, List.map_map,
                List.map_replicate]
              rfl
        | iface r _ =>
          dsimp only
          cases takeItems (rest.length + 1) k rest with
          | none => rfl
          | some x =>
            obtain ⟨args, tail⟩ := x
            cases tail with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              rw [introductionOf_onto look h]
              cases introductionOf sc r args with
              | none => rfl
              | some y =>
                obtain ⟨gi, g⟩ := y
                simp only [forwardedArgs_onto look h, List.map_append, List.map_map, List.map_replicate]
                refine congrArg₂ (· ++ ·) ?_ rfl
                apply List.map_congr_left
                intro x _
                obtain ⟨j, a⟩ := x
                rcases a with _ | ⟨_ | _ | _ | _ | _, _ | _⟩ <;> rfl

theorem itemSteps_kept {sc : NameScope} (h : Kept pr l3 p m sc) {it : Modules.TyW}
    (cov : SourceRecord.tokensCovered sc.f (p.view sc.f) it = true) {pt : Point} {tok t k : Nat}
    {nxt : NameScope} (hx : ConstStep.binding t nxt k ∈ Kernel.constItemSteps sc pt tok it) :
    Kept pr l3 p m nxt := by
  cases it with
  | nil => simp [Kernel.constItemSteps] at hx
  | cons x rest =>
    cases x with
    | name q k' =>
      have hc := head_covered cov pt default
      cases hg : groupTarget sc pt default q with
      | none => simp [Kernel.constItemSteps, hg] at hx
      | some g =>
        cases g with
        | binding r b =>
          cases hs : Kernel.scopeOf sc r b with
          | none => simp [Kernel.constItemSteps, hg, hs] at hx
          | some src =>
            cases hb : b.bindsTo with
            | none => simp [Kernel.constItemSteps, hg, hs, hb] at hx
            | some y =>
              obtain ⟨target, args⟩ := y
              simp only [Kernel.constItemSteps, hg, hs, hb, List.mem_append, List.mem_map, List.mem_range,
                List.mem_replicate] at hx
              rcases hx with ⟨_, _, e⟩ | ⟨_, e⟩
              · cases e
                exact (groupTarget_binding look h hc hg).kept h.prog hs
              · cases e
        | iface r i =>
          exfalso
          simp only [Kernel.constItemSteps, hg] at hx
          revert hx
          split
          · split
            · simp only [List.mem_append, List.mem_map, List.mem_replicate]
              rintro (⟨⟨j, a⟩, _, e⟩ | ⟨_, e⟩)
              · revert e
                try dsimp only
                split <;> intro e <;> cases e
              · cases e
            · simp
          · simp
    | const c => cases rest <;> simp [Kernel.constItemSteps] at hx
    | _ => simp [Kernel.constItemSteps] at hx

omit look in
theorem constSteps_cons (sc : NameScope) (pt : Point) (start : Nat) (it : Modules.TyW)
    (rest : List Modules.TyW) :
    Kernel.constSteps sc pt start (it :: rest) =
      Kernel.constItemSteps sc pt start it ++ Kernel.constSteps sc pt (start + it.length) rest := by
  let f := fun (acc : Nat × List (List ConstStep)) (item : Modules.TyW) =>
    (acc.1 + item.length, Kernel.constItemSteps sc pt acc.1 item :: acc.2)
  have acc : ∀ (xs : List Modules.TyW) (n : Nat) (out : List (List ConstStep)),
      (xs.foldl f (n, out)).2 = (xs.foldl f (n, [])).2 ++ out := by
    intro xs
    induction xs with
    | nil => intro n out; rfl
    | cons x xs ih =>
      intro n out
      rw [List.foldl_cons, List.foldl_cons]
      change (xs.foldl f (n + x.length, Kernel.constItemSteps sc pt n x :: out)).2 =
        (xs.foldl f (n + x.length, [Kernel.constItemSteps sc pt n x])).2 ++ out
      rw [ih _ (_ :: out), ih _ [_], List.append_assoc, List.singleton_append]
  change (rest.foldl f (start + it.length, [Kernel.constItemSteps sc pt start it])).2.reverse.flatten =
    Kernel.constItemSteps sc pt start it ++ (rest.foldl f (start + it.length, [])).2.reverse.flatten
  rw [acc _ _ [_]]
  simp

/-- The steps of a covered list in a kept scope, for every list, not only a
declaration's top-level items. -/
theorem constSteps_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) :
    ∀ (items : List Modules.TyW) (start : Nat),
      (∀ w ∈ items, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true) →
      Kernel.constSteps (onto (read p m).program sc) pt start items =
        (Kernel.constSteps sc pt start items).map (stepOnto (read p m).program)
  | [], _, _ => rfl
  | it :: rest, start, cov => by
    rw [constSteps_cons, constSteps_cons, itemSteps_onto look fmt h (cov it List.mem_cons_self),
      constSteps_onto fmt h pt rest _ (fun w hw => cov w (List.mem_cons_of_mem _ hw)), List.map_append]

theorem constSteps_kept {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point} {start : Nat}
    {items : List Modules.TyW} (cov : ∀ w ∈ items, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true)
    {t k : Nat} {nxt : NameScope} (hx : ConstStep.binding t nxt k ∈ Kernel.constSteps sc pt start items) :
    Kept pr l3 p m nxt := by
  induction items generalizing start with
  | nil => simp [Kernel.constSteps] at hx
  | cons it rest ih =>
    rw [constSteps_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact itemSteps_kept look h (cov it List.mem_cons_self) hx
    · exact ih (fun w hw => cov w (List.mem_cons_of_mem _ hw)) hx

/-- At equal fuel and equal keys read, a const position read from a kept
scope reads the same chain in both programs. -/
theorem position_onto (fmt : SourceFormat p) : ∀ (n : Nat) (seen : List FullArguments.Key)
    {src : NameScope} (j : Nat), Kept pr l3 p m src →
    bindingConstFrom n seen (onto (read p m).program src) j =
      (bindingConstFrom n seen src j).map fun x => (onto (read p m).program x.1, x.2) := by
  intro n
  induction n with
  | zero => intro seen src j _; rfl
  | succ n ih =>
    intro seen src j h
    have same : FullArguments.key (onto (read p m).program src) = FullArguments.key src := rfl
    simp only [bindingConstFrom, same, onto_d]
    by_cases old : FullArguments.key src ∈ seen
    · simp only [old, ↓reduceIte, Option.map_none]
    · simp only [old, ↓reduceIte]
      cases hb : src.d.bindsTo with
      | none => rfl
      | some y =>
        obtain ⟨target, args⟩ := y
        simp only [Option.bind_eq_bind, Option.bind_some]
        have cov := (kept_args fmt h hb).1
        rw [constSteps_onto look fmt h none args 1 cov, List.getElem?_map]
        cases hs : (Kernel.constSteps src none 1 args)[j]? with
        | none => rfl
        | some s =>
          cases s with
          | direct tok c => rfl
          | other => rfl
          | binding t nxt k => exact ih _ k (constSteps_kept look h cov (List.mem_of_getElem? hs))

omit look in
/-- A position's writer is in the program of the scope it starts from. -/
theorem position_program : ∀ (n : Nat) (seen : List FullArguments.Key) (src : NameScope) (j : Nat)
    {s : NameScope} {k : Nat} {c : Modules.ConstW},
    bindingConstFrom n seen src j = some (s, k, c) → s.p = src.p := by
  intro n
  induction n with
  | zero => intro seen src j s k c h; simp [bindingConstFrom] at h
  | succ n ih =>
    intro seen src j s k c h
    simp only [bindingConstFrom] at h
    by_cases old : FullArguments.key src ∈ seen
    · simp [old] at h
    · simp only [old, ↓reduceIte] at h
      cases hb : src.d.bindsTo with
      | none => simp [hb] at h
      | some y =>
        obtain ⟨target, args⟩ := y
        simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
        cases hs : (Kernel.constSteps src none 1 args)[j]? with
        | none => simp [hs] at h
        | some st =>
          cases st with
          | direct tok c' =>
            simp only [hs] at h
            cases h
            rfl
          | other => simp [hs] at h
          | binding t nxt k' =>
            simp only [hs] at h
            obtain ⟨r, b, scope⟩ := ExpansionFuel.steps_scope (List.mem_of_getElem? hs)
            obtain ⟨_, back, _⟩ := FullArguments.source_key scope
            exact (ih _ _ _ h).trans (congrArg NameScope.p back).symm

omit look in
private theorem home_map {q : Modules.Program} {o : Option (NameScope × Nat × Modules.ConstW)}
    (hp : ∀ s k c, o = some (s, k, c) → s.p = p) :
    (o.map fun x => (onto q x.1, x.2)).map (fun (sc, k, x) => ({ sc with p := p }, k, x)) = o := by
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨s, k, c⟩ := x
    have e := hp s k c rfl
    cases s
    simp only at e
    subst e
    rfl

/-- The third conjunct of `bindingReads`: each side reads at its own bound. -/
theorem scopes_position (fmt : SourceFormat p) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) (j : Nat) :
    (bindingConst (FullArguments.bound (read p m).program) (NameScope.of pr l3 (read p m).program n f d) j).map
      (fun (sc, k, x) => ({ sc with p := p }, k, x)) =
    bindingConst (FullArguments.bound p) (NameScope.of pr l3 p n f d) j := by
  have kb : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  obtain ⟨hf, hd⟩ := decl_record (retained_decl h)
  have memP := FullArguments.decl_key hf hd pr l3
  obtain ⟨hfQ, hdQ⟩ := decl_record (restricted_decl look h)
  have memQ := FullArguments.decl_key hfQ hdQ pr l3
  let N := max (FullArguments.bound (read p m).program) (FullArguments.bound p)
  have sa : bindingConst N (NameScope.of pr l3 (read p m).program n f d) j =
      bindingConst (FullArguments.bound (read p m).program) (NameScope.of pr l3 (read p m).program n f d) j :=
    ExpansionFuel.position_settled memQ (Nat.le_max_left _ _) j
  have sb : bindingConst N (NameScope.of pr l3 p n f d) j =
      bindingConst (FullArguments.bound p) (NameScope.of pr l3 p n f d) j :=
    ExpansionFuel.position_settled memP (Nat.le_max_right _ _) j
  have core : (bindingConst N (NameScope.of pr l3 (read p m).program n f d) j).map
      (fun (sc, k, x) => ({ sc with p := p }, k, x)) = bindingConst N (NameScope.of pr l3 p n f d) j :=
    (congrArg (Option.map _) (position_onto look fmt N [] j kb)).trans
      (home_map (fun _ _ _ e => position_program N [] _ j e))
  rw [← sa, ← sb]
  exact core

end Kernel.L3.ModuleInput
