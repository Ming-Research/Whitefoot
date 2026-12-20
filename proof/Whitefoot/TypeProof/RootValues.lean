import Whitefoot.TypeProof.Names
import Whitefoot.TypeProof.RootProjection
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.RootRows

/-! # Types of evaluated values at a successful entry -/

namespace Kernel.L3.RootValues

open Modules (CallW ExprW StmtW)

variable {e : SuccessfulEntry} {i : Instance} {sc : NameScope} {t : Ty}

/-- Keep the open type for projection and substitution, and the closed
type for the checks made at this instance. -/
structure Ready (e : SuccessfulEntry) (sc : NameScope) (i : Instance) (t : Ty) : Prop where
  domain : Scope.domain sc e.inv t
  closed : Closed e (AtInstance i t)

def Constant (sc : NameScope) (i : Instance) (a : CArg) : Prop :=
  ConstScoped (Scope.ncOf sc) a ∧ ∃ n, a.subst (constants i.args) = .lit n

theorem Facts.argument (facts : Facts e) (reach : e.reaches i)
    (defined : Defined e.pr e.l3 e.p i.fn sc) (items : Scope.Items sc e.inv)
    {s : Modules.Site} {a : Argument} (used : ArgumentUse sc s a) (proj : typePart a = some t) :
    Ready e sc i t := by
  have kinds := (RootArguments.definition_facts e facts.checks i sc reach defined).2.1
  have domain := items.valid s a used t proj
  obtain ⟨b, sub⟩ := substitute_exists facts.expanded kinds (items.full s a used)
  have src := facts.written reach defined (.inr used) sub
  exact ⟨domain, src.atInstance facts.expanded reach kinds proj sub domain⟩

theorem Facts.constArgument (facts : Facts e) (reach : e.reaches i)
    (defined : Defined e.pr e.l3 e.p i.fn sc) {s : Modules.Site} {a : CArg}
    (used : Use sc s (.constant a)) (scope : ConstScoped (Scope.ncOf sc) a) :
    Constant sc i a := by
  obtain ⟨_, _, passed⟩ := e.modules
  obtain ⟨home, kinds, quiet⟩ := RootArguments.definition_facts e facts.checks i sc reach defined
  have fromUse := (RootArguments.traced_at facts.traced passed home).1 _ (.inl ⟨s, used⟩) a (.self _)
  refine ⟨scope, ?_⟩
  rcases RootArguments.literal_of_from home (RootArguments.consts_literal (facts.lits i reach).1)
      (const_length kinds) quiet facts.evals fromUse with lit | ⟨k, rfl, le⟩
  · exact lit
  · rw [const_length kinds] at le
    exact (Nat.not_lt_of_ge le scope).elim

variable {id : DeclId} {ts : List Ty} {cs : List CArg}

theorem Ready.arg (h : Ready e sc i (.named id ts cs)) (ht : t ∈ ts) :
    Ready e sc i t := by
  refine ⟨⟨(applied_named.mp h.domain.1).2 _ ht, (scoped_named.mp h.domain.2).1 _ ht⟩, ?_⟩
  have closed := h.closed
  rw [AtInstance, Ty.subst, substList_eq_map] at closed
  exact closed.arg (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem Ready.named (arity : Arity e.inv id ts cs) (tys : ∀ u ∈ ts, Ready e sc i u)
    (args : ∀ a ∈ cs, Constant sc i a)
    (top : ∀ m n, id = .program m n → Witness e (AtInstance i (.named id ts cs))) :
    Ready e sc i (.named id ts cs) := by
  refine ⟨ArgumentType.named arity (fun u hu => (tys u hu).domain) (fun a ha => (args a ha).1), ?_⟩
  simp only [AtInstance, Ty.subst, substList_eq_map] at top ⊢
  refine Closed.named ?_ ?_ ?_ top
  · obtain ⟨d, hd, nt, nc⟩ := arity
    refine ⟨d, hd, by simpa using nt, ?_⟩
    rcases nc with count | ⟨rfl, runtime⟩
    · exact .inl (by simpa using count)
    · exact .inr ⟨rfl, runtime⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (tys v hv).closed
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (args b hb).2

theorem builders : RootRows.Builders e.inv (Ready e sc i) (Constant sc i) := by
  refine ⟨?_, ?_, ?_, fun n => ⟨True.intro, n, rfl⟩, ?_⟩
  · refine ⟨ArgumentType.unit, ⟨?_, ?_⟩⟩ <;>
      simp [AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies, Scoped,
        Ty.paramsIn, Ty.namedIn, Ty.withArgs]
  · intro b s prim
    refine ⟨?_, ⟨?_, ?_⟩⟩ <;>
      simp [Scope.domain, ArgumentType, AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies,
        Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, prim]
  · intro b prim
    refine ⟨?_, ⟨?_, ?_⟩⟩ <;>
      simp [Scope.domain, ArgumentType, AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies,
        Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, prim]
  · intro d us ds fixed arity tys cs
    exact Ready.named arity tys cs fun m n eq => (fixed m n eq).elim

theorem Ready.constArg (h : Ready e sc i (.named id ts cs)) {a} (mem : a ∈ cs) :
    Constant sc i a := by
  have c := h.closed.concrete
  rw [AtInstance, Ty.subst] at c
  exact ⟨(scoped_named.mp h.domain.2).2 a mem,
    c.2.2.2 _ _ _ List.mem_cons_self _ (List.mem_map.mpr ⟨a, mem, rfl⟩)⟩

theorem Facts.field (facts : Facts e) (reach : e.reaches i)
    (kinds : i.args.map Argument.kind = header sc) {name variant u ro owner}
    (ready : Ready e sc i t) (get : fieldOf e.inv t name variant = some (u, ro, owner)) :
    Ready e sc i u := by
  cases t with
  | named d us ds =>
    obtain ⟨⟨decl, hd, nt, nc⟩, _⟩ := applied_named.mp ready.domain.1
    obtain ⟨f, mem, rfl⟩ := Scope.field_mem hd get
    have row := find_mem hd
    obtain ⟨own, decls⟩ := facts.decls.1
    rw [decls] at row
    rcases List.mem_append.mp row with fixed | program
    · exact RootRows.template builders (fun _ hx => ready.arg hx) (fun _ hx => ready.constArg hx)
        (Nat.le_of_eq nt.symm) (RootRows.fixedField facts.decls.1 fixed mem ds.length)
    obtain ⟨⟨m, n, decl'⟩, _, eq⟩ := List.mem_map.mp program
    have head : d = .program m n := (congrArg Prod.fst eq).symm
    subst d
    have domain := Scope.field facts.decls ready.domain get
    obtain ⟨app, scoped⟩ := atInstance_domain reach kinds domain
    refine ⟨domain, ?_⟩
    rcases nc with count | ⟨_, _, _, bad, _⟩
    · have openField := (facts.decls.2.2.2 _ _ (find_mem hd) f mem).2
      rw [← nt, ← count] at openField
      have receiver := ready.closed
      rw [AtInstance, Ty.subst, substList_eq_map] at receiver
      rw [AtInstance, subst_comp _ _ openField] at app scoped ⊢
      exact facts.programField receiver hd mem app scoped
    · cases bad
  | _ => cases get

theorem rules (facts : Facts e) (reach : e.reaches i) (kinds : i.args.map Argument.kind = header sc) :
    Scope.Rules e.inv (Ready e sc i) := by
  refine ⟨builders.unit, builders.int 64 false rfl, ?_, ?_, fun h get => facts.field reach kinds h get⟩
  · intro d u us ds ready
    exact ready.arg List.mem_cons_self
  · intro b u ready
    exact (ready.closed.concrete.2.2.1 b (AtInstance i u) List.mem_cons_self).elim

/-! ## External results at a written expression -/

theorem external {pr l3 p m f d} (given : ExternalResults pr l3 p)
    (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {j : Nat} {s : StmtW} {x : ExprW} (pos : (j, s) ∈ Modules.indexed d.stmts)
    (mem : x ∈ s.exprs) :
    externalAt (typeDecl (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2 j x = true := by
  unfold ExternalResults externalResults at given
  have decl := List.all_eq_true.mp (List.all_eq_true.mp given m hm) (f, d) hd
  have stmts := (Bool.and_eq_true_iff.mp decl).2
  exact List.all_eq_true.mp (List.all_eq_true.mp stmts (j, s) pos) x mem

variable {last : TCtx} {j : Nat} {c : CallW}

def Actuals (e : SuccessfulEntry) (sc : NameScope) (i : Instance) (j : Nat) (c : CallW) : Prop :=
  ∀ xs, (expandArgs sc (some j) c.site c.targs).1 = some xs →
    (∀ u ∈ XArg.types xs, Ready e sc i u) ∧ ∀ a ∈ XArg.consts xs, Constant sc i a

/-- The declaration's own reports, even when the caller is in a
different module. -/
structure Reading (e : SuccessfulEntry) (sc : NameScope) : Prop where
  checked : CheckedScope sc e.inv
  items : Scope.Items sc e.inv
  reports : DeclarationReports sc
  shape : SourceRecord.shape sc.d = true
  program : sc.pr = e.pr ∧ sc.l3 = e.l3 ∧ sc.p = e.p

theorem Facts.reading (facts : Facts e) {m f d} (home : m ∈ e.p.unitModules)
    (mem : (f, d) ∈ moduleDecls e.p m) : Reading e (NameScope.of e.pr e.l3 e.p m f d) := by
  obtain ⟨sel, u, passed⟩ := e.modules
  have checked := Names.checkedScope home (facts.args m home).1 mem
  have reports := (moduleReportSources _ _ sel _ u passed m home).2.declarations f d mem
  obtain ⟨_, _, fd⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, hd, eq⟩ := List.mem_map.mp fd
  cases eq
  exact ⟨checked, Scope.items facts.expanded facts.args passed.source checked, reports,
    passed.source.shape _ _ hd, rfl, rfl, rfl⟩

theorem Facts.atScope (facts : Facts e) {r} (scope : ScopeOf e.pr e.l3 e.p r sc) : Reading e sc := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  exact facts.reading hm hd

theorem Reading.clean (reading : Reading e sc) : writtenType8Faults sc e.inv = [] := by
  rw [reading.checked.2.2.2.2.2]
  exact (Scope.argumentChecks reading.reports.arguments).2

theorem Reading.expand (reading : Reading e sc) (facts : Facts e)
    (hc : (j, c) ∈ sc.d.writtenCalls) {ws xs}
    (mem : ∀ w ∈ ws, w ∈ c.bare ++ c.targs)
    (ok : (expandArgs sc (some j) c.site ws).1 = some xs) :
    ∃ as, Expands sc (some j) c.site ws as ∧ (∀ a ∈ as, ArgumentUse sc c.site a) ∧
      XArg.types xs = typeParts as ∧ XArg.consts xs = constants as := by
  obtain ⟨as, exp, uses⟩ := Scope.callExpansion hc facts.expanded lookupUnique reading.checked
    reading.items reading.clean mem ok
  obtain ⟨ys, exactRead, tys, cs, _⟩ := e.faithful.2.2.2.2.1 _ _ _ _ _ exp
  rw [exactRead] at ok
  cases ok
  exact ⟨as, exp, uses, tys, cs⟩

theorem Reading.actuals (reading : Reading e sc) (facts : Facts e)
    (reach : e.reaches i) (defined : Defined e.pr e.l3 e.p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) : Actuals e sc i j c := by
  intro xs ok
  obtain ⟨as, _, uses, tys, cs⟩ := reading.expand facts hc (fun _ h => List.mem_append_right _ h) ok
  rw [tys, cs]
  constructor
  · intro u hu
    obtain ⟨a, ha, proj⟩ := PartTypes.mem_typeParts hu
    exact facts.argument reach defined reading.items (uses a ha) proj
  · intro a ha
    have used := uses _ (GeneratedProof.constant_mem ha)
    have full : fullArgument sc (header sc) (.constant a) = true :=
      reading.items.full c.site _ used _ (.self _)
    rw [fullArgument, Scope.nconst] at full
    exact facts.constArgument reach defined (.inr used) (Scope.constScope full)

theorem Reading.construct (reading : Reading e sc) (facts : Facts e)
    (reach : e.reaches i) (defined : Defined e.pr e.l3 e.p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) {v}
    (get : Scope.resolved sc e.inv (some j) c = some (.construct id v)) :
    Scope.Constructed (Ready e sc i) sc e.inv (some j) c id := by
  intro _ _ xs read _ _ _
  obtain ⟨as, exp, _, tys, cs⟩ := reading.expand facts hc (fun _ h => List.mem_append_left _ h) read
  have result : Construction sc c.site id as := by
    refine ⟨some j, c, .inl ⟨j, rfl, hc⟩, rfl, ⟨v, ?_⟩, exp⟩
    rw [reading.checked.2.2.2.2.2] at get
    exact get
  rw [tys, cs]
  exact facts.argument reach defined reading.items (.inr (.inr ⟨id, as, result, rfl⟩)) rfl

/-- The caller substitutes into a full function term. The reachable
callee has exactly the projections used in the typing substitution. -/
theorem Reading.sourceCall (reading : Reading e sc) (facts : Facts e)
    (reach : e.reaches i) (defined : Defined e.pr e.l3 e.p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) {m f d xs}
    (get : Scope.resolved sc e.inv (some j) c = some (.source m f d))
    (ok : (expandArgs sc (some j) c.site c.targs).1 = some xs) :
    ∃ ys, e.reaches ⟨.decl m d.name, ys⟩ ∧
      typeParts ys = (XArg.types xs).map (AtInstance i) ∧
      constants ys = (XArg.consts xs).map (CArg.subst (constants i.args)) := by
  obtain ⟨as, exp, uses, tys, cs⟩ := reading.expand facts hc (fun _ h => List.mem_append_right _ h) ok
  let r := Modules.DeclRef.decl m d.name
  have call : Call sc c.site (.function r as) := by
    refine ⟨j, c, hc, rfl, ?_⟩
    rw [reading.checked.2.2.2.2.2] at get
    unfold Scope.resolved at get
    simp only [TargetOf, Id.run, get]
    exact ⟨as, exp, rfl⟩
  have full : Projectable sc (.function r as) := by
    intro b sub
    cases sub with
    | self => trivial
    | function _ _ x _ hx hb => exact reading.items.full _ _ (uses x hx) _ hb
  have kinds := (RootArguments.definition_facts e facts.checks i sc reach defined).2.1
  obtain ⟨b, sub⟩ := substitute_exists facts.expanded kinds full
  have sub' := sub
  rw [substitute] at sub'
  obtain ⟨ys, sublist, rfl⟩ := Option.map_eq_some_iff.mp sub'
  have edge : Calls e.pr e.l3 e.p i ⟨r, ys⟩ := ⟨c.site, sc, _, defined, call, sub⟩
  refine ⟨ys, GeneratedProof.joinWalk reach (.next _ _ _ edge (.refl _)), ?_⟩
  rw [tys, cs]
  exact subst_parts facts.expanded.2.2.2.1 sublist

theorem binary {op l r site} (program : ProgramInventory e.inv)
    (context : last.sc = sc ∧ last.inv = e.inv)
    (input : externalAt last j (.infix op l r site) = true) {x y : Ty}
    (left : ((atomTy last (some j) l).run {}).1 = some (.owned x))
    (right : ((atomTy last (some j) r).run {}).1 = some (.owned y))
    (hx : Ready e sc i x) (hy : Ready e sc i y)
    (out : sc.l3.opResult op [] [x,y] = some t) : Ready e sc i t := by
  simp only [externalAt, Id.run, left, right, Option.bind_some, MT.ownedTy?,
    context.1, context.2, out] at input
  refine RootRows.operation builders program input (by simp) ?_
  simp only [List.forall_mem_cons]
  exact ⟨hx, hy, fun _ h => nomatch h⟩

private theorem resolvedAt {target : CalleeIs} {inv : Inventory}
    (context : last.sc = sc ∧ last.inv = inv)
    (get : Scope.resolved sc inv (some j) c = some target) :
    ((resolveCallee last (some j) c).run {}).1 = some target := by
  have found := (Scope.resolve (cx := last) (pt := some j) (c := c)).run {}
  rw [context.1, context.2, get] at found
  exact found

theorem operation {name : String} (program : ProgramInventory e.inv)
    (context : last.sc = sc ∧ last.inv = e.inv)
    (input : externalAt last j (.call c) = true) (args : Actuals e sc i j c)
    (target : Scope.resolved sc e.inv (some j) c = some (.op name)) :
    Scope.CallFacts (Ready e sc i) sc e.inv last (some j) c (some (.op name)) := by
  intro xs read ts written us operands values u out
  simp only [externalAt, Id.run, resolvedAt context target, context.1, context.2, read,
    Option.bind_some, written, operands, out] at input
  exact RootRows.operation builders program input
    (fun v hv => (args xs read).1 v (Scope.opTypes written v hv)) values

theorem preludeCall {name : String} (context : last.sc = sc ∧ last.inv = e.inv)
    (input : externalAt last j (.call c) = true) (args : Actuals e sc i j c)
    (target : Scope.resolved sc e.inv (some j) c = some (.prelude name)) :
    Scope.CallFacts (Ready e sc i) sc e.inv last (some j) c (some (.prelude name)) := by
  intro sig given xs read agree mt mem
  simp only [externalAt, Id.run, resolvedAt context target, context.1, given] at input
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  let dst := preludeScope sc.pr sc.l3 name sig
  change preludeResults last name sig = true at input
  unfold preludeResults at input
  rw [context.1, context.2] at input
  have test := List.all_eq_true.mp input x hx
  obtain ⟨own, template⟩ := Bool.and_eq_true_iff.mp test
  have ne : (x.kind == "&") = false := by simpa using own
  cases ok : elabTy dst none default x.ty with
  | error r =>
    change ((elabTy dst none default x.ty).toOption.any _) = true at template
    rw [ok] at template
    cases template
  | ok u =>
    change ((elabTy dst none default x.ty).toOption.any
      (resultTemplate e.inv (typeBinders sig.generics).length (Scope.ncOf dst))) = true at template
    rw [ok] at template
    have sizes := Scope.lengths (sc := dst) agree
    have le := (Scope.typeBinderBound dst).trans (Nat.le_of_eq sizes.1)
    change Scope.Has (Ready e sc i) ((paramMT dst x).subst (XArg.types xs) (XArg.consts xs))
    simp only [paramMT, ne, Bool.false_eq_true, ↓reduceIte, elabTy!, ok, MT.subst, Scope.Has]
    have valid : resultTemplate e.inv (typeBinders dst.d.header.generics).length (Scope.ncOf dst) u =
        true := template
    rw [sizes.2] at valid
    exact RootRows.template builders (args xs read).1 (args xs read).2 le valid

end Kernel.L3.RootValues
