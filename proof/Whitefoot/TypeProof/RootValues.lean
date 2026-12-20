import Whitefoot.TypeProof.Roots
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.RootRows

/-! # Types of evaluated values at a successful entry -/

namespace Kernel.L3.RootValues

open Modules (CallW ExprW StmtW)

variable {e : SuccessfulEntry} {i : Instance} {sc : NameScope} {t : Ty}

/-- Retain full requests even for receivers that occur only between
place steps. A projected type alone cannot recover function arguments. -/
def Witness (e : SuccessfulEntry) (t : Ty) : Prop :=
  ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some t

structure Closed (e : SuccessfulEntry) (t : Ty) : Prop where
  concrete : Concrete e.inv t
  requests : ∀ m n ts cs, Ty.named (.program m n) ts cs ∈ t.withArgs →
    Witness e (.named (.program m n) ts cs)

/-- Keep the open type for projection and substitution, and the closed
type for the checks made at this instance. -/
structure Ready (e : SuccessfulEntry) (sc : NameScope) (i : Instance) (t : Ty) : Prop where
  domain : Scope.domain sc e.inv t
  closed : Closed e (AtInstance i t)

def Constant (sc : NameScope) (i : Instance) (a : CArg) : Prop :=
  ConstScoped (Scope.ncOf sc) a ∧ ∃ n, a.subst (constants i.args) = .lit n

variable {id : DeclId} {ts : List Ty} {cs : List CArg}

theorem Closed.arg (h : Closed e (.named id ts cs)) (ht : t ∈ ts) : Closed e t := by
  have sub : ∀ u ∈ t.withArgs, u ∈ (Ty.named id ts cs).withArgs := by
    intro u hu
    rw [Ty.withArgs, withArgsList_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
  obtain ⟨⟨app, scope, runs, lits⟩, asks⟩ := h
  exact ⟨⟨(applied_named.mp app).2 _ ht, (scoped_named.mp scope).1 _ ht,
    fun b u mem => runs b u (sub _ mem), fun d us vs mem => lits d us vs (sub _ mem)⟩,
    fun m n us vs mem => asks m n us vs (sub _ mem)⟩

theorem Closed.named (arity : Arity e.inv id ts cs) (tys : ∀ u ∈ ts, Closed e u)
    (lits : ∀ a ∈ cs, ∃ n, a = .lit n)
    (top : ∀ m n, id = .program m n → Witness e (.named id ts cs)) :
    Closed e (.named id ts cs) := by
  refine ⟨⟨applied_named.mpr ⟨arity, fun u hu => (tys u hu).concrete.1⟩,
    scoped_named.mpr ⟨fun u hu => (tys u hu).concrete.2.1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨n, rfl⟩ := lits a ha
    trivial
  · intro b u mem
    simp only [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with impossible | ⟨v, hv, inside⟩
    · cases impossible
    · exact (tys v hv).concrete.2.2.1 b u inside
  · intro d us ds mem
    rw [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with same | ⟨v, hv, inside⟩
    · cases same
      exact lits
    · exact (tys v hv).concrete.2.2.2 d us ds inside
  · intro m n us ds mem
    rw [Ty.withArgs, withArgsList_eq, List.mem_cons, List.mem_flatMap] at mem
    rcases mem with same | ⟨v, hv, inside⟩
    · cases same
      exact top m n rfl
    · exact (tys v hv).requests m n us ds inside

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

theorem rules (fields : ∀ {t name variant u ro owner}, Ready e sc i t →
    fieldOf e.inv t name variant = some (u, ro, owner) → Ready e sc i u) :
    Scope.Rules e.inv (Ready e sc i) := by
  refine ⟨builders.unit, builders.int 64 false rfl, ?_, ?_, fields⟩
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
