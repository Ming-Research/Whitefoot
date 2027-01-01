import Fixtures.MemberStores
import Whitefoot.CallProof.WriteDefinitions

/-! # Which declaration can be external to a member? [PAR-2] -/

namespace WriteDefinitions
open Kernel Kernel.CallProof

example {f : SourceFn} {loop p : SPos} {s : Tree} {name : String}
    (header : stmtAt f.body loop = some s)
    (pos : p ∈ (SoloMember.iteration loop).positions f) (decl : name ∈ declaredBy f p) :
    (declaredInside (.iteration loop) f).contains name = true := by
  cases inside : (declaredInside (.iteration loop) f).contains name with
  | true => rfl
  | false =>
    obtain ⟨_, bad⟩ := external_statement pos decl inside
      (by intro q eq; cases eq; exact ⟨s, header⟩)
    cases bad

example {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, (ctx.declares p .write)[i]? = some u ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ :=
  declared_binding_at bound outer

-- Synthetic turn numbers. An installation in the disputed turn
-- has not yet edited its predecessor.
example : ∃ d, d = 5 ∧ LastCompleted (fun i => i = 2 ∨ i = 5 ∨ i = 7) 1 7 d := by
  obtain ⟨d, h⟩ := last_completed (fun i => i = 2 ∨ i = 5 ∨ i = 7) (show 1 < 7 by decide)
  have bound := h.latest 5 (by decide) (by decide) (.inr (.inl rfl))
  have source := h.source
  have before := h.before
  exact ⟨d, by omega, h⟩

example : ∃ d, d = 1 ∧ LastCompleted (fun i => i = 1 ∨ i = 7) 1 7 d := by
  obtain ⟨d, h⟩ := last_completed (fun i => i = 1 ∨ i = 7) (show 1 < 7 by decide)
  have source := h.source
  have before := h.before
  exact ⟨d, by omega, h⟩

end WriteDefinitions

namespace WriteDefinitions
open Kernel Kernel.CallProof

example {P : Type} {m : Machine P} {q : Place} {key ty : String}
    {typeOf : String → Option String} {rootTy : Machine P → Root → Option String}
    {outside : String → Prop} {external : Machine P → Root → Prop}
    {listed : Machine P → String → Place → Prop}
    (types : MemberDeclarationTypes OwnFixture.cells typeOf outside rootTy external listed)
    (live : q.root.inLifetime m) (whole : q.path = [])
    (decl : rootTy m q.root = some ty) (want : typeOf key = some ty) :
    PositionTyped OwnFixture.cells m.store q (some ty) (typeOf key) := by
  apply position_of_declaration types live decl
  · simp [whole]
  · simp [lastPart, whole]
  · exact .inl ⟨whole, want⟩

-- The declaring node is below the statement. Its index still includes
-- the other statements in this member and excludes its initializer.
example {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ p :: after)
    (stmt : ctx.stmt? p = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, ctx.view.accesses[(before.flatMap ctx.statementAccesses).length + i]? = some u ∧
      u.own = false ∧ u.defines = true ∧ u.use.writes = true ∧
      ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ :=
  let_view_at positions stmt simple kind bound outer

example
    {ctx : MemberCtx} {pos : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ pos :: after)
    (stmt : ctx.stmt? pos = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f pos)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, ctx.view.accesses[(before.flatMap ctx.statementAccesses).length + i]? = some u ∧
      u.place = some (declaredKey ctx pos name) ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ (declaredKey ctx pos name).here = pos := by
  obtain ⟨u, listed, own, flag, mode, place⟩ :=
    let_key_at positions stmt simple kind bound outer
  exact ⟨u, listed, place, own, flag, mode, rfl⟩

end WriteDefinitions

namespace WriteDefinitions
open Kernel Kernel.CallProof

-- The receiving owner can be a grandparent. A member which keeps the
-- reference itself stops the lookup at the immediate parent.
example {f : SourceFn} {inside : MemberAt} {act own : ActId} {pi : PosInfo}
    {pos : SPos} {fn name : String} {refs : List String} {i : Nat}
    (atCursor : (((runMember fn f (some inside) act pos pi refs).bound.filter
      fun n => (Place.binding own n).outsideCopies)[i]?) = some name)
    (kept : inside.keeps name = true) :
    (runMember fn f (some inside) act pos pi refs).owner own name = act := by
  have owner := run_receiver atCursor
  simpa [homeIn, MemberAt.home, kept] using owner

example {ctx : MemberCtx} {outside : List String} {own : ActId} {name : String} {i : Nat}
    (atCursor : ((boundRefs ctx.f ctx.member.region outside).filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name)
    (external : ctx.inner.contains name = false)
    (reference : ∀ t, ctx.tys.lookup name ≠ some (.owned t)) :
    ctx.bindsReference = true :=
  binds_at_cursor atCursor external reference

end WriteDefinitions

open Kernel Kernel.CallProof in
example
    {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {loop : SPos} {cells : List String} {within : List (List SoloMember)}
    {outside : List String} {own : ActId} {name : String} {i : Nat}
    (atCursor : ((boundRefs f (SoloMember.iteration loop).region outside).filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name)
    (external : (MemberCtx.of prm src f outer (.iteration loop) cells within).inner.contains name = false)
    (reference : ∀ t, (MemberCtx.of prm src f outer (.iteration loop) cells within).tys.lookup name ≠
      some (.owned t)) :
    memberOf prm src f outer (.iteration loop) cells within = none :=
  rejected_handback atCursor external reference
