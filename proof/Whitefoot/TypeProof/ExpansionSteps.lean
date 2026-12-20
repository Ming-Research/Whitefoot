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

end Kernel.L3.ModuleInput
