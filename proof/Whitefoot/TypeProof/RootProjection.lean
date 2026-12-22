import Whitefoot.TypeProof.RootArguments

/-! # From full applications to the types of values

Keep the request for a program nominal before erasing function arguments.
Only the projected const positions have to be closed to read their
literal values. A type parameter left by substitution would violate scope.
-/

namespace Kernel.L3.RootValues

open RootArguments

variable {e : SuccessfulEntry} {i : Instance} {sc : NameScope} {t : Ty}
  {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}

/-- Retain full requests even for receivers that occur only between
place steps. A projected type alone cannot recover function arguments. -/
def Witness (e : SuccessfulEntry) (t : Ty) : Prop :=
  ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some t

structure Closed (e : SuccessfulEntry) (t : Ty) : Prop where
  concrete : Concrete e.inv t
  requests : ∀ m n ts cs fs, Ty.named (.program m n) ts cs fs ∈ t.withArgs →
    Witness e (.named (.program m n) ts cs fs)

theorem Closed.arg (h : Closed e (.named id ts cs fs)) (ht : t ∈ ts) : Closed e t := by
  have sub : ∀ u ∈ t.withArgs, u ∈ (Ty.named id ts cs fs).withArgs := by
    intro u hu
    rw [Ty.withArgs, withArgsList_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
  obtain ⟨⟨app, scope, runs, lits⟩, asks⟩ := h
  exact ⟨⟨(applied_named.mp app).2.1 _ ht, (scoped_named.mp scope).1 _ ht,
    fun b u mem => runs b u (sub _ mem), fun d us vs gs mem => lits d us vs gs (sub _ mem)⟩,
    fun m n us vs gs mem => asks m n us vs gs (sub _ mem)⟩

theorem Closed.named (arity : Arity e.inv id ts cs fs) (tys : ∀ u ∈ ts, Closed e u)
    (lits : ∀ a ∈ cs, ∃ n, a = .lit n) (fns : ∀ g ∈ fs, AppliedFn e.inv g ∧ ScopedFn 0 0 g)
    (top : ∀ m n, id = .program m n → Witness e (.named id ts cs fs)) :
    Closed e (.named id ts cs fs) := by
  refine ⟨⟨applied_named.mpr ⟨arity, fun u hu => (tys u hu).concrete.1, fun g hg => (fns g hg).1⟩,
    scoped_named.mpr ⟨fun u hu => (tys u hu).concrete.2.1, ?_, fun g hg => (fns g hg).2⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨n, rfl⟩ := lits a ha
    trivial
  · intro b u mem
    simp only [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with impossible | ⟨v, hv, inside⟩
    · cases impossible
    · exact (tys v hv).concrete.2.2.1 b u inside
  · intro d us ds gs mem
    rw [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with same | ⟨v, hv, inside⟩
    · cases same
      exact lits
    · exact (tys v hv).concrete.2.2.2 d us ds gs inside
  · intro m n us ds gs mem
    rw [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with same | ⟨v, hv, inside⟩
    · cases same
      exact top m n rfl
    · exact (tys v hv).requests m n us ds gs inside

variable {a b : Argument} {s : Modules.Site}

/-- A source of requests for all program heads in a full argument,
including those below a fixed wrapper. -/
structure Source (e : SuccessfulEntry) (b : Argument) : Prop where
  literal : ClosedLiteral b
  request : ∀ m n xs, Subterm b (.nominal (.program m n) xs) →
    ∀ d, e.inv.find? (.program m n) = some d → Needed e.pr e.l3 e.p e.r (.nominal (.program m n) xs)

theorem Source.part (src : Source e b) (h : Subterm b a) : Source e a :=
  ⟨fun v hv => src.literal v (GeneratedProof.trans h hv),
    fun m n xs sub => src.request m n xs (GeneratedProof.trans h sub)⟩

theorem Source.of_requests (reach : e.reaches i) (lit : ClosedLiteral b)
    (site : Modules.Site) (ask : ∀ d, Demands e.pr e.l3 e.p b d → d.request = site →
      Requested e.pr e.l3 e.p i d) : Source e b := by
  refine ⟨lit, ?_⟩
  intro m n xs sub d found
  obtain ⟨_, file, dv, hd, rfl, _⟩ := PartTypes.program_entry found
  let demand : NominalDemand := ⟨NameScope.of e.pr e.l3 e.p m file dv, xs, site⟩
  exact ⟨i, demand, reach, ask demand ⟨hd, rfl, sub⟩ rfl, rfl⟩

theorem Source.project (src : Source e b) (proj : typePart b = some t)
    (app : Applied e.inv t) (scope : Scoped 0 0 t) : Closed e t := by
  induction t using tyInduction generalizing b with
  | int | float | unit =>
    refine ⟨⟨app, scope, ?_, ?_⟩, ?_⟩ <;> simp [Ty.withArgs]
  | param j => exact (Nat.not_lt_zero j (scope.1 j (by simp [Ty.paramsIn]))).elim
  | run => cases b <;> simp [typePart] at proj
  | named d us ds gs ih =>
    have head : ∃ xs, b = .nominal d xs ∧ us = typeParts xs ∧ ds = constants xs ∧ gs = fnParts xs := by
      cases b <;> simp [typePart] at proj
      obtain ⟨rfl, rfl, rfl, rfl⟩ := proj
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    obtain ⟨xs, rfl, rfl, rfl, rfl⟩ := head
    obtain ⟨arity, apps, fapps⟩ := applied_named.mp app
    obtain ⟨scopes, consts, fscopes⟩ := scoped_named.mp scope
    refine Closed.named arity ?_ ?_ (fun g hg => ⟨fapps g hg, fscopes g hg⟩) ?_
    · intro u hu
      obtain ⟨x, hx, eq⟩ := PartTypes.mem_typeParts hu
      exact ih u hu (src.part (.nominal d xs x x hx (.self x))) eq (apps u hu) (scopes u hu)
    · intro c hc
      exact src.literal c (.nominal _ _ _ _ (GeneratedProof.constant_mem hc) (.self _))
        (closed_of_scoped (consts c hc))
    · intro m n eq
      subst d
      obtain ⟨decl, found, _⟩ := arity
      exact ⟨_, src.request m n xs (.self _) decl found, rfl⟩

/-- The two projections of an instance have the lengths expected in
both its signature and its definition. -/
theorem atInstance_domain (reach : e.reaches i) (kinds : i.args.map Argument.kind = header sc)
    (h : ArgumentType e.inv (boundsOf sc sc.d) (constBinders sc.d.header.generics).length t) :
    Applied e.inv (AtInstance i t) ∧ Scoped 0 0 (AtInstance i t) := by
  obtain ⟨closed, _, _, _, _, applied, _⟩ := e.view e.r e.entry i reach
  have nt : (typeParts i.args).length = (boundsOf sc sc.d).length := by
    rw [(argument_counts i.args).1, kinds]
    exact PartTypes.header_types sc
  have scope := h.2
  rw [← nt, ← const_length kinds] at scope
  exact ⟨h.1.subst (fun t ht => applied t (key_mem ht)) _ (functions_applied i.args applied),
    scope.subst (types_scoped i.args closed) (constants_scoped closed) (functions_scoped i.args closed)⟩

theorem Source.atInstance (ea : ExpandedArguments) (src : Source e b)
    (reach : e.reaches i) (kinds : i.args.map Argument.kind = header sc)
    (proj : typePart a = some t) (sub : substitute i.args a = some b)
    (h : ArgumentType e.inv (boundsOf sc sc.d) (constBinders sc.d.header.generics).length t) :
    Closed e (AtInstance i t) := by
  obtain ⟨app, scope⟩ := atInstance_domain reach kinds h
  have eq := (ea.2.2.2.1 _ _ _ sub).2
  rw [proj] at eq
  exact src.project eq app scope

private theorem keepActual {xs ys : List Argument} {k j b}
    (read : actual xs k j = some b) : actual (xs ++ ys) k j = some b := by
  unfold actual at *
  rw [List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
  exact read

/-- A full substitution needs function parameters as well as the
parameters retained by the projected type. The ordinal of each
parameter is present in the ordered vector. -/
theorem substitute_prefix (ea : ExpandedArguments) {xs ys : List Argument}
    (kinds : xs.map Argument.kind = header sc) (full : Projectable sc a) :
    ∃ b, substitute (xs ++ ys) a = some b := by
  revert full
  refine @Argument.rec
    (fun x => Projectable sc x → ∃ b, substitute (xs ++ ys) x = some b)
    (fun us => (∀ x ∈ us, Projectable sc x) → ∃ zs, substituteList (xs ++ ys) us = some zs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro j h
    obtain ⟨b, sub, _⟩ := PartTypes.formal_actual (P := fun _ => True) ea kinds
      (by simp) .ty j (h _ (.self _))
    exact ⟨b, keepActual (xs := xs) (ys := ys) (k := .ty) (j := j) sub⟩
  · intro j h
    obtain ⟨b, sub, _⟩ := PartTypes.formal_actual (P := fun _ => True) ea kinds
      (by simp) .fn j (h _ (.self _))
    exact ⟨b, keepActual (xs := xs) (ys := ys) (k := .fn) (j := j) sub⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ _ _ => ⟨_, rfl⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ => ⟨_, rfl⟩
  · intro d ys ih h
    obtain ⟨zs, eq⟩ := ih fun x hx u hu => h u (.nominal d ys x u hx hu)
    exact ⟨.nominal d zs, by simp [substitute, eq]⟩
  · intro r ys ih h
    obtain ⟨zs, eq⟩ := ih fun x hx u hu => h u (.function r ys x u hx hu)
    exact ⟨.function r zs, by simp [substitute, eq]⟩
  · exact fun _ => ⟨[], rfl⟩
  · intro x ys head tail h
    rw [List.forall_mem_cons] at h
    obtain ⟨b, hb⟩ := head h.1
    obtain ⟨zs, hz⟩ := tail h.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz]⟩

theorem substitute_exists (ea : ExpandedArguments) {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) (full : Projectable sc a) :
    ∃ b, substitute xs a = some b := by
  simpa only [List.append_nil] using substitute_prefix (ys := []) ea kinds full

/-- ArgumentSubstitution holds for every term. Applying it below
a nominal head gives both list projections at once, independently
of the head and without forming a request for it. -/
theorem subst_parts (law : ArgumentSubstitution) {xs ys zs : List Argument}
    (sub : substituteList xs ys = some zs) :
    typeParts zs = (typeParts ys).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) ∧
      constants zs = (constants ys).map (CArg.subst (constants xs)) ∧
      fnParts zs = (fnParts ys).map (FnTy.subst (typeParts xs) (constants xs) (fnParts xs)) := by
  have proj (head : DeclId) := (law xs (.nominal head ys) (.nominal head zs)
    (by simp [substitute, sub])).2
  have eq := proj (.prelude "Box")
  simp only [typePart, Option.map_some, Ty.subst, substList_eq_map, fnSubstList_eq_map,
    Option.some.injEq, Ty.named.injEq] at eq
  exact eq.2

/-! ## Sources at the four reading positions -/

structure Facts (e : SuccessfulEntry) : Prop where
  checks : RootChecks e
  evals : WrittenEvaluation e.pr e.l3 e.p
  lits : EntryLiterals e
  traced : ConstsTraced
  boundary : BoundaryConstsQuiet
  expanded : ExpandedArguments
  once : InventoryConditionsGiveOnce
  args : ArgumentsPass e.pr e.l3 e.p
  decls : Declarations e.inv
  fields : FieldProjection e.pr e.l3 e.p
  applications : ConstApplications e.pr e.l3 e.p
  types : BoundaryConstTypes

theorem Facts.written (facts : Facts e) (reach : e.reaches i)
    (defined : Defined e.pr e.l3 e.p i.fn sc) (used : Use sc s a)
    (sub : substitute i.args a = some b) : Source e b := by
  obtain ⟨_, _, passed⟩ := e.modules
  obtain ⟨scope, kinds, quiet⟩ := definition_facts e facts.checks i sc reach defined
  have lit := use_literal scope (facts.lits i reach).1 kinds quiet facts.evals
    ((traced_at facts.traced passed scope).1 a (.inl ⟨s, used⟩)) sub
  exact .of_requests reach lit s fun d => Requested.written sc s a b d defined used sub

theorem Facts.signature (facts : Facts e) (reach : e.reaches i)
    (hb : boundaryScope e.pr e.l3 e.p i.fn = some sc) (item : SignatureItem sc a)
    (sub : substitute i.args a = some b) : Source e b := by
  obtain ⟨_, _, passed⟩ := e.modules
  have lits := (facts.lits i reach).1
  obtain ⟨scope, kinds, quiet⟩ := boundary_facts facts.boundary e facts.checks reach lits sc hb
  have lit := use_literal scope lits kinds quiet facts.evals
    ((traced_at facts.traced passed scope).1 a (.inr item)) sub
  have inf : Inferred e.pr e.l3 e.p i sc.d.site b := .signature sc a b hb item sub
  exact .of_requests reach lit sc.d.site fun d => Requested.inferred _ b d inf

theorem Facts.constant (facts : Facts e) (reach : e.reaches i)
    (defined : Defined e.pr e.l3 e.p i.fn sc) {dst : NameScope} (read : (s, dst) ∈ constantSources sc)
    (item : ItemAt dst none dst.d.site dst.d.constTy a) (sub : substitute [] a = some b) :
    Source e b := by
  obtain ⟨_, _, passed⟩ := e.modules
  have scope := (definition_facts e facts.checks i sc reach defined).1
  have lit := constant_literal facts.evals
    ((traced_at facts.traced passed scope).2 _ dst read a item) sub
  have inf : Inferred e.pr e.l3 e.p i s b := .constant sc s dst a b defined read item sub
  exact .of_requests reach lit s fun d => Requested.inferred s b d inf

theorem Facts.nested (facts : Facts e) (reach : e.reaches i) {parent : NominalDemand}
    (req : Requested e.pr e.l3 e.p i parent) (used : Use parent.scope s a)
    (sub : substitute parent.args a = some b) : Source e b := by
  obtain ⟨_, _, passed⟩ := e.modules
  obtain ⟨_, source⟩ := requested_source req
  have scope := PartTypes.scope_of_demand source
  obtain ⟨_, _, _, full, _⟩ := e.view e.r e.entry i reach
  have kinds := requested_header facts.once facts.args source (full parent req)
  obtain ⟨quiet, _⟩ := (facts.checks i reach).2 parent req
  have lit := use_literal scope ((facts.lits i reach).2 parent req) kinds quiet facts.evals
    ((traced_at facts.traced passed scope).1 a (.inl ⟨s, used⟩)) sub
  exact .of_requests reach lit parent.request fun d => Requested.nested parent s a b d req used sub

/-! ## Selection at the full request of the receiver -/

/-- The declaration found by field lookup is the one that supplied the
request. Uniqueness here concerns the declaration, never the erased
arguments of a type. -/
private theorem Facts.requested_field (facts : Facts e) (reach : e.reaches i)
    {parent : NominalDemand} (req : Requested e.pr e.l3 e.p i parent) {decl : Decl}
    (found : e.inv.find? (.program parent.scope.m parent.scope.d.name) = some decl)
    {f : Field} (mem : f ∈ decl.allFields) :
    ∃ b, Source e b ∧ typePart b = some (f.ty.subst (typeParts parent.args) (constants parent.args) (fnParts parent.args)) := by
  obtain ⟨_, source⟩ := requested_source req
  obtain ⟨_, _, _, full, _⟩ := e.view e.r e.entry i reach
  have kinds := requested_header facts.once facts.args source (full parent req)
  have eq : decl = elaborate parent.scope parent.scope.d := by
    have ref := (PartTypes.program_entry found).1
    apply PartTypes.unique_decl facts.decls.2.1.1 (find_mem found)
    apply List.mem_append.mpr
    right
    refine List.mem_filterMap.mpr ⟨_, source.1, ?_⟩
    dsimp only
    rw [ref, ← source.2.1]
  rw [eq] at mem
  have fields := facts.fields _ _ _ source.1
  dsimp only at fields
  rw [← source.2.1] at fields
  obtain ⟨w, _, a, b, _, _, use, _, sub, proj⟩ := fields parent.args kinds f mem
  exact ⟨b, facts.nested reach req use sub, proj⟩

theorem Facts.programField (facts : Facts e) {m n decl f}
    (parent : Closed e (.named (.program m n) ts cs fs))
    (found : e.inv.find? (.program m n) = some decl) (mem : f ∈ decl.allFields)
    (applied : Applied e.inv (f.ty.subst ts cs fs)) (scope : Scoped 0 0 (f.ty.subst ts cs fs)) :
    Closed e (f.ty.subst ts cs fs) := by
  obtain ⟨a, ⟨j, demand, reach, requested, rfl⟩, part⟩ :=
    parent.requests m n ts cs fs List.mem_cons_self
  simp only [NominalDemand.term, typePart, Option.some.injEq, Ty.named.injEq, DeclId.program.injEq] at part
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := part
  obtain ⟨b, src, proj⟩ := facts.requested_field reach requested found mem
  exact src.project proj applied scope

end Kernel.L3.RootValues
