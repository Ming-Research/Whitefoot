import Whitefoot.TypeProof.ArgumentHeads
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.SelectedNames

/-! # The declaring record of a binding and its member table -/

namespace Kernel.L3.ArgumentExpansion

open Modules (BoundUnit DeclRef DeclView ModId FileId Site TyW WTok)

variable {u : BoundUnit} {sc : NameScope} {q : Modules.Path} {pt : Point} {s : Site}
  {r : DeclRef} {b : DeclView}

/-- The local facts available each time the induction enters a declaration.
In particular these facts do not depend on formation of the fields. -/
structure Checked (u : BoundUnit) (sc : NameScope) : Prop where
  source : Selection.InUnit u sc
  locals : sc.locals = localsOf sc.d
  shape : SourceRecord.shape sc.d = true
  names : ArgumentNamesResolved sc
  initializers : InitializersResolved sc
  ok : argumentFaults sc = []
  reports : ApplicationReports sc

theorem checked {pr l3 p m f d} (reports : ApplicationReportChecks)
    (pass : ArgumentsPass pr l3 p) (records : CompleteRecords p)
    (unit : Modules.boundUnit p = .ok u) (home : m ∈ u.modules)
    (file : f ∈ p.recordsOf m) (decl : d ∈ (p.view f).decls) :
    Checked u (NameScope.of pr l3 p m f d) := by
  have mem : (f, d) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨f, file, List.mem_map.mpr ⟨d, decl, rfl⟩⟩
  have hm : m ∈ p.unitModules := by simpa [Modules.Program.unitModules, unit] using home
  obtain ⟨inv, _, each⟩ := pass m hm
  obtain ⟨init, names, ok⟩ := each f d mem
  exact ⟨⟨unit, home, file, decl⟩, rfl, records f d decl, names, init, ok, reports pr l3 p m hm inv f d mem⟩

theorem Checked.enter (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    {dst : NameScope} (home : Selection.Home u r) (scope : scopeOf sc r b = some dst) :
    Checked u dst := by
  obtain ⟨⟨m, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp scope
  obtain ⟨hm, hf, hd⟩ := Selection.source found home
  exact checked reports pass records h.source.formed hm hf hd

/-- A selected binding uses the record found by declSource. The inventory
and the actual path ensure the declaring file is among the unit's records. -/
theorem binding_scope (source : Selection.InUnit u sc) (path : q ∈ sc.d.paths)
    (target : groupTarget sc pt s q = some (.binding r b)) :
    ∃ src, scopeOf sc r b = some src ∧ r = .decl src.m b.name ∧
      Selection.InUnit u src ∧ src.d = b ∧ b.kind = .binding := by
  have home := source.binding path target
  have hit : PartTypes.resolved sc q = some (.decl r b) := by
    unfold groupTarget at target
    split at target <;> try contradiction
    rename_i ref d cls found
    split at target
    · cases target
      exact (PartTypes.target_source rfl found).1
    · split at target <;> cases target
  have present (n : ModId) (eq : r = .decl n b.name) (_ : sc.p.isRegistered n = true)
      (allowed : sc.p.mayName sc.m n = true) (ne : n ≠ sc.m)
      (_ : b ∈ (sc.p.view n.interfaceFile).decls) : n.interfaceFile ∈ sc.p.recordsOf n := by
    rw [eq] at home
    exact Modules.Selection.imported_interface source.formed source.home home ne allowed
  obtain ⟨src, scope, ref⟩ := Resolution.resolved_scope
    (pr := sc.pr) (l3 := sc.l3) (d := sc.d) (q := q) present source.file hit
  have selected : SelectsBinding sc pt s [[.name q 0]] r b src :=
    ⟨_, List.mem_cons_self, q, List.mem_cons_self, target, scope⟩
  obtain ⟨_, decl, kind, _⟩ := binding_source selected
  exact ⟨src, scope, ref, source.scope home scope, decl, kind⟩

/-- The two places where a binding member can be supplied. An entry's
own callee is separate from the raw tokens of its arguments. -/
def MemberOccurrence (d : DeclView) (pt : Point) (s : Site) (q : Modules.Path) : Prop :=
  (pt = none ∧ ∃ e ∈ d.entries, e.qualifier = [] ∧ s = e.site ∧ q = e.fn) ∨
    ∃ k rest, (pt, s, q, k, 0, rest) ∈ rawTokens d

theorem MemberOccurrence.raw {qs : Site} {items : List TyW}
    (atRaw : RawFunction sc pt s qs q [] items) : MemberOccurrence sc.d pt s q := by
  obtain ⟨ordinal, k, a, rest, tail, token, _, read⟩ := atRaw
  cases take : takeItems (rest.length + 1) (a + k) rest with
  | none => simp [fnArgumentItems, take] at read
  | some pair =>
    obtain ⟨ws, more⟩ := pair
    unfold fnArgumentItems at read
    rw [take] at read
    change some (ws.take a, ws.drop a, more) = some ([], items, tail) at read
    have size := congrArg List.length (Prod.mk.inj (Option.some.inj read)).1
    rw [List.length_take, taken_count take, List.length_nil] at size
    have zero : a = 0 := by omega
    subst a
    exact .inr ⟨k, rest, List.mem_of_getElem? token⟩

theorem MemberOccurrence.path {d : DeclView} (use : MemberOccurrence d pt s q)
    (long : ¬ q.comps.length < 2) :
    { q with comps := q.comps.dropLast } ∈ d.paths := by
  have inPath : { q with comps := q.comps.dropLast } ∈ q.callablePaths := by
    simp [Modules.Path.callablePaths, long]
  rcases use with ⟨_, e, mem, _, _, rfl⟩ | ⟨k, rest, token⟩
  · exact Selection.written_entry mem _ List.mem_cons_self _ inPath
  · obtain ⟨_, _, _, hw, hm⟩ := Resolution.raw_origin token
    exact Selection.written_raw hw _ hm _ inPath

theorem Checked.member_step (h : Checked u sc) (kind : sc.d.kind = .binding)
    (use : MemberOccurrence sc.d pt s q) {j : Nat} (mem : DeclaredMember sc pt s q r b j) :
    BindingStep sc.pr sc.l3 sc.p (.decl sc.m sc.d.name) r := by
  have home : sc.m ∈ sc.p.unitModules := by
    simpa [Modules.Program.unitModules, h.source.formed] using h.source.home
  have decl : (sc.f, sc.d) ∈ moduleDecls sc.p sc.m :=
    List.mem_flatMap.mpr ⟨_, h.source.file, List.mem_map.mpr ⟨_, h.source.decl, rfl⟩⟩
  have self : NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d = sc := by
    unfold NameScope.of
    rw [← h.locals]
  refine ⟨_, home, _, _, decl, kind, rfl, ?_⟩
  right
  rcases use with ⟨rfl, e, he, empty, rfl, rfl⟩ | ⟨k, rest, token⟩
  · exact .inl ⟨e, he, empty, b, j, self.symm ▸ mem⟩
  · exact .inr ⟨pt, s, q, k, rest, token, b, j, self.symm ▸ mem⟩

/-- Resolution of the target binding's own header suffices to find the
interface. Neither its application nor its entries have been expanded. -/
theorem Checked.declaredInterface (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (use : MemberOccurrence sc.d pt s q) (group : fnArgGroup sc q pt s = some (.binding r b)) :
    ∃ i, declaredBindingInterface sc r b = some i := by
  obtain ⟨long, target⟩ := fnArgGroup_member_prefix group
  have path := use.path long
  obtain ⟨src, loc, _, _, decl, kind⟩ := binding_scope h.source path target
  have other := h.enter reports pass records (h.source.binding path target) loc
  have shape := other.shape
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have present := eq_of_beq shape.2.2.2.2.2.1
  rw [decl, kind] at present
  obtain ⟨⟨name, args⟩, app⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_, ir, i, found, _⟩ := other.names.1 name args (by rw [decl]; exact app)
  rw [decl] at found
  exact ⟨i, declaredBindingInterface_iff.mpr ⟨src, name, args, ir, loc, app, found⟩⟩

/-- If the application checks left selection pending, the binding
induction can still descend along the declared member. -/
theorem Checked.missing_member (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    {qualifier : List TyW} (use : qualifier = [] → MemberOccurrence sc.d pt s q)
    (missing : MissingTable sc q pt s qualifier) :
    qualifier = [] ∧ ∃ r b j, DeclaredMember sc pt s q r b j ∧ bindingInterface sc r b = none := by
  obtain ⟨empty, r, b, group, absent, member⟩ := missing
  obtain ⟨i, decl⟩ := h.declaredInterface reports pass records (use empty) group
  obtain ⟨j, found⟩ := member i decl
  exact ⟨empty, r, b, j, found, absent⟩

theorem Checked.bindingKinds (h : Checked u sc) {items : List TyW} {dst : NameScope}
    {xs : List Argument} (binds : sc.d.bindsTo = some (q, items))
    (result : BindingResult sc q items dst xs) : xs.map Argument.kind = header dst := by
  apply Classical.byContradiction
  intro wrong
  obtain ⟨_, report⟩ := h.reports.binding q items binds dst xs result wrong
  rw [h.ok] at report
  contradiction

theorem Checked.interfacePositions_eq (h : Checked u sc) (kind : sc.d.kind = .interface) :
    (header sc).map some = interfacePositions sc.d := by
  have fmt := h.shape
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
  have groups := (clean h.ok).groups
  unfold groupFaults at groups
  have hdr := (List.append_eq_nil_iff.mp groups).2
  rw [ite_eq_left (show (sc.d.kind == .interface) = true by rw [kind]; rfl)] at hdr
  have params : ∀ row ∈ Modules.indexed sc.d.header.generics,
      row.2.kind = "" ∨ row.2.kind = "const" := by
    rintro ⟨i, g⟩ row
    have mem := List.mem_of_getElem? (indexed_iff.mp row)
    have allowed := List.filterMap_eq_nil_iff.mp hdr g mem
    have valid := SourceRecord.generic_ok fmt.1 mem
    change g.kind = "" ∨ g.kind = "const"
    unfold SourceRecord.genericParam at valid
    split at valid <;> simp_all
  unfold header expandParams interfacePositions
  conv => rhs; rw [← PartTypes.indexed_snd sc.d.header.generics]
  generalize Modules.indexed sc.d.header.generics = rows at params ⊢
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, g⟩ := x
    have tail := ih (fun y hy => params y (List.mem_cons_of_mem _ hy))
    have hg : g.kind = "" ∨ g.kind = "const" := params _ List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, List.map_append, tail]
    rcases hg with hg | hg <;> simp [hg, kindOf]

private theorem distinct (h : Clean sc) {i : Nat} {member : Modules.MemberView}
    (pos : sc.d.members[i]? = some member) :
    ∀ old ∈ sc.d.members.take i, old.name ≠ member.name := by
  have groups := h.groups
  unfold groupFaults at groups
  have members := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp groups).1).2
  have ok := List.filterMap_eq_nil_iff.mp members _ (indexed_iff.mpr pos)
  intro old earlier eq
  have dup : (sc.d.members.take i).any (·.name == member.name) = true :=
    List.any_eq_true.mpr ⟨old, earlier, by simp [eq]⟩
  simp [dup] at ok

/-- FN-3 checks each supplied entry at its ordinal and looks for each
required name. Distinct interface members turn coverage into equality,
including the empty table. -/
private theorem table_eq {entries : List Modules.BindEntry} (h : Clean sc)
    (ordered : ∀ (k : Nat) (e : Modules.BindEntry), entries[k]? = some e →
      (sc.d.members.map (·.name))[k]? = some e.member)
    (covers : ∀ name ∈ sc.d.members.map (·.name), entries.any (·.member == name) = true) :
    entries.map (·.member) = sc.d.members.map (·.name) := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map]
  cases he : entries[k]? with
  | some e => exact (ordered k e he).symm
  | none =>
    rw [List.getElem?_map]
    cases hm : sc.d.members[k]? with
    | none => rfl
    | some m =>
      obtain ⟨e, mem, same⟩ := List.any_eq_true.mp
        (covers m.name (List.mem_map.mpr ⟨m, List.mem_of_getElem? hm, rfl⟩))
      obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp mem
      have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp pos).choose
        (List.getElem?_eq_none_iff.mp he)
      have atJ := ordered j e pos
      rw [List.getElem?_map] at atJ
      obtain ⟨old, before, name⟩ := Option.map_eq_some_iff.mp atJ
      have earlier : (sc.d.members.take k)[j]? = some old := by
        simpa [List.getElem?_take, lt] using before
      exact (distinct h hm old (List.mem_of_getElem? earlier) (name.trans (eq_of_beq same))).elim

private theorem interface_resolved {iface : DeclView}
    (group : groupTarget sc none s q = some (.iface r iface)) :
    PartTypes.resolved sc q = some (.decl r iface) ∧ iface.kind = .interface := by
  unfold groupTarget at group
  split at group <;> try contradiction
  rename_i r i cls found
  split at group
  · cases group
  split at group
  case isFalse => cases group
  rename_i isIface
  have kind : i.kind = .interface := by
    cases e : i.kind <;> rw [e] at isIface <;> first | rfl | cases isIface
  cases group
  exact ⟨(PartTypes.target_source rfl found).1, kind⟩

theorem Checked.table (h : Checked u sc) {dst : NameScope} (other : Checked u dst)
    {items : List TyW} {args : List XArg} (binds : sc.d.bindsTo = some (q, items))
    (target : BindingTarget sc q dst)
    (success : (expandArgs sc none (sc.d.sitesAt 0 0 sc.d.site).argument items).1 = some args) :
    sc.d.entries.map (·.member) = dst.d.members.map (·.name) := by
  obtain ⟨ref, iface, group, loc⟩ := target
  have decl : dst.d = iface := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  have resolved := interface_resolved group
  have hit := (Resolution.interface_lookups (s := (sc.d.sitesAt 0 0 sc.d.site).argument)
    resolved.1 resolved.2 h.locals).2
  unfold Resolution.bindUse at hit
  have ok := (clean h.ok).binding
  simp only [bindingFaults, binds, hit, success] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i notEmpty
    rw [ok] at notEmpty
    contradiction
  rename_i empty
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at empty
  apply table_eq (clean other.ok)
  · intro k e pos
    have good := List.filterMap_eq_nil_iff.mp empty (k, e) (indexed_iff.mpr pos)
    repeat' split at good <;> try contradiction
    rename_i size order
    have lt : k < (iface.members.map (·.name)).length := Nat.lt_of_not_ge size
    rw [decl, List.getElem?_eq_getElem lt, List.getElem_map]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] at order
    exact congrArg some order
  · split at ok <;> try contradiction
    rename_i missing
    rw [decl]
    intro name mem
    simpa using List.find?_eq_none.mp missing name mem

/-- Publish the application followed by the entries only after checking both
against the actual interface declaration. The projection law is used on the
already constructed application, never to assume that its arguments expand. -/
theorem Checked.publish (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (encoding : ArgumentEncoding) {items : List TyW} {xs ys : List Argument}
    (binds : sc.d.bindsTo = some (q, items))
    (app : Expands sc none (sc.d.sitesAt 0 0 sc.d.site).argument items xs)
    (entries : Expands sc none sc.d.site (sc.d.entries.map entryItem) ys) :
    FullArguments.Body sc (xs ++ ys) := by
  obtain ⟨dst, target⟩ := h.names.1 q items binds
  have kinds := h.bindingKinds (dst := dst) (xs := xs) binds ⟨target, app⟩
  obtain ⟨_, enc⟩ := encoding
  obtain ⟨args, success, _⟩ := enc.expandedKinds app
  obtain ⟨ref, iface, group, loc⟩ := target
  have resolved := interface_resolved group
  have path : q ∈ sc.d.paths := by simp [Modules.DeclView.paths, binds]
  have hit := (Resolution.interface_lookups (s := sc.d.site) resolved.1 resolved.2 h.locals).2
  have home := h.source.declaration (use := Resolution.bindUse q sc.d.site) (.inr path) hit
  have other := h.enter reports pass records home loc
  have decl : dst.d = iface := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  have ok := other.interfacePositions_eq (by rw [decl]; exact resolved.2)
  have table := h.table other binds ⟨ref, iface, group, loc⟩ (args := args) (by rw [success])
  refine ⟨q, items, dst, xs, ys, binds, ⟨ref, iface, group, loc⟩, app, ?_, table, entries, rfl⟩
  simpa only [← kinds, List.map_map, Function.comp_def] using ok

/-- Keep the function at each entry position when assembling the body.
This uses the original entry list, including its order and multiplicity. -/
private theorem entry_list {es : List Modules.BindEntry}
    (each : ∀ e ∈ es, ∃ a, Expands sc none e.site [entryItem e] [a] ∧ a.kind = .fn) :
    ∃ ys, Expands sc none sc.d.site (es.map entryItem) ys ∧ ys.length = es.length ∧
      ∀ a ∈ ys, a.kind = .fn := by
  induction es with
  | nil => exact ⟨[], .nil _ _ _, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons e es ih =>
    obtain ⟨a, one, fn⟩ := each e List.mem_cons_self
    obtain ⟨ys, more, len, fns⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: ys, .append _ _ _ _ _ [a] ys (expansion_at one _) more,
      congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨fn, fns⟩⟩

/-- The binding induction returns both the whole group and the ability
to use any of its entries by ordinal. -/
structure Supplied (src : NameScope) (zs : List Argument) : Prop where
  body : FullArguments.Body src zs
  member : ∀ j, j < src.d.entries.length →
    ∃ a, bindingMemberArg src.d j zs = some a ∧ a.kind = .fn

theorem Checked.supply (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (encoding : ArgumentEncoding) {items : List TyW} {xs : List Argument}
    (binds : sc.d.bindsTo = some (q, items))
    (app : Expands sc none (sc.d.sitesAt 0 0 sc.d.site).argument items xs)
    (each : ∀ e ∈ sc.d.entries, ∃ a, Expands sc none e.site [entryItem e] [a] ∧ a.kind = .fn) :
    ∃ zs, Supplied sc zs := by
  obtain ⟨ys, entries, len, fns⟩ := entry_list each
  refine ⟨xs ++ ys, h.publish reports pass records encoding binds app entries, ?_⟩
  intro j lt
  have valid : j < ys.length := by rw [len]; exact lt
  refine ⟨ys[j], ?_, fns _ (List.getElem_mem valid)⟩
  unfold bindingMemberArg
  rw [List.length_append, len, Nat.add_sub_cancel, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem valid]

private theorem index_lt {α : Type} {xs : List α} {p : α → Bool} {j : Nat}
    (hit : xs.findIdx? p = some j) : j < xs.length := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      simp [List.findIdx?_cons, hx] at hit
      subst j
      simp
    | false =>
      simp only [List.findIdx?_cons, hx, Bool.false_eq_true, ↓reduceIte] at hit
      obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Nat.succ_lt_succ (ih found)

/-- Lookup and expansion read the same declared interface. Use its
member ordinal in the suffix after all application arguments. -/
theorem Supplied.boundMember {src : NameScope} {zs : List Argument} {j : Nat}
    (body : Supplied src zs) (loc : scopeOf sc r b = some src)
    (hit : fnArgTarget sc q pt s = .ok (.member r b j)) :
    ∃ a, Expands sc pt s [[.fnArg q 0]] [a] ∧ a.kind = .fn := by
  obtain ⟨group, other, target, args, ir, iface, source, app, dest, idx⟩ :=
    DeclaredMember.of_target hit
  have prefixTarget := (fnArgGroup_member_prefix group).2
  have whole := FullArguments.binding_expands prefixTarget loc body.body
  have decl : src.d = b := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  have same : other = src := Option.some.inj (source.symm.trans loc)
  subst other
  obtain ⟨name, items, dst, _, _, written, ⟨ref, i, found, scope⟩, _, _, members, _, _⟩ := body.body
  rw [decl, app] at written
  have sameName := (Prod.mk.inj (Option.some.inj written)).1
  subst name
  rw [decl, dest] at found
  have sameInterface := (GroupTarget.iface.inj (Option.some.inj found)).2
  subst i
  have view : dst.d = iface := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  have len := congrArg List.length members
  rw [List.length_map, List.length_map, view] at len
  obtain ⟨a, pick, fn⟩ := body.member j (by rw [len]; exact index_lt idx)
  rw [decl] at pick
  exact ⟨a, .boundMember _ _ _ _ _ _ _ _ _ _ hit loc whole pick fn, fn⟩

end Kernel.L3.ArgumentExpansion
