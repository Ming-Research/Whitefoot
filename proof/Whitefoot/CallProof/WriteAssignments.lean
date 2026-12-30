import Whitefoot.CallProof.WriteSources

/-! # Writes contributed by the target of an assignment [PAR-1] -/

namespace Kernel.CallProof

def targetEntries (c : MemberCtx) (p : SPos) : Option ResolvedPlace → List (FootAccess SitePlace)
  | some q => [c.access p .write q]
  | none => [{ use := .write, place := none }, { use := .read, place := none }]

theorem target_flags (c : MemberCtx) (p : SPos) (q : Option ResolvedPlace) :
    (regionAccess c p .write q).defines = false ∧ (regionAccess c p .write q).use.writes = true := by
  cases q with
  | none => exact ⟨rfl, rfl⟩
  | some q =>
    refine ⟨rfl, ?_⟩
    cases cell : c.cellOf q <;> simp [regionAccess, MemberCtx.access, cell, MemberCtx.otherUse, Use.writes]

variable {c : MemberCtx} {p : SPos} {s target : Tree} {rest : List Tree}
  {h : Nat} {q : Option ResolvedPlace}

def setTargets (c : MemberCtx) (p : SPos) (s target : Tree) (rest : List Tree) :=
  c.placesAt p target (!callsOut c.prm c.src (.node "set_stmt" (s :: target :: rest)))

private theorem before_append {α : Type} {xs : List α} {a : α} {i : Nat}
    (hit : xs[i]? = some a) (ys : List α) : (xs ++ ys)[i]? = some a := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]

/-- A move from a projection consumes its owner. The footprint does
not resolve that owner by treating the moved field as the target. -/
theorem move_part_at {entry : Bool} {m : Tok} {t : Tree} {fuel : Nat}
    (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
    (projected : t.kids.length ≠ 1) :
    (c.treeAccesses p (fuel+1) entry (.node "atom" [.leaf m, t]))[0]? =
      some { use := .write, place := none } := by
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "atom" = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ite_false, ite_true, kind, kindsAt, List.flatMap_cons, List.flatMap_nil,
    show (t.kids.length == 1) = false by simp [projected], unplaced, footUse,
    List.cons_append, List.getElem?_cons_zero]

theorem move_whole_at {entry : Bool} {m : Tok} {t : Tree} {fuel : Nat}
    (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
    (whole : t.kids.length = 1) (operand : (c.placesAt p t entry)[h]? = some q) :
    (c.treeAccesses p (fuel+1) entry (.node "atom" [.leaf m, t]))[
      (((c.placesAt p t entry).take h).flatMap (targetEntries c p)).length]? =
      some (regionAccess c p .write q) := by
  have first : (targetEntries c p q)[0]? = some (regionAccess c p .write q) := by
    cases q <;> rfl
  have atTarget := flattened_at (targetEntries c p) operand first
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "atom" = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ite_false, ite_true, kind, kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    whole, footUse]
  apply before_append
  exact atTarget

#print axioms move_part_at
#print axioms move_whole_at

/-- The index counts both entries of any preceding unresolved target.
An assignment whose expression calls out evaluates its target later. -/
theorem set_target_at
    (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
    (operand : (c.placesAt p target
      (!callsOut c.prm c.src (.node "set_stmt" (s :: target :: rest))))[h]? = some q) :
    (c.plainAccesses p (.node "set_stmt" (s :: target :: rest)))[
      (((setTargets c p s target rest).take h).flatMap (targetEntries c p)).length]? =
      some (regionAccess c p .write q) := by
  have first : (targetEntries c p q)[0]? = some (regionAccess c p .write q) := by
    cases q <;> rfl
  have hit := flattened_at (targetEntries c p) operand first
  let stmt := Tree.node "set_stmt" (s :: target :: rest)
  have fuel : (stmt.tokens.length + 1) * 128 = (stmt.tokens.length * 128 + 127) + 1 := by omega
  unfold MemberCtx.plainAccesses
  rw [fuel, MemberCtx.treeAccesses]
  simp only [show isProofNode "set_stmt" = false from rfl,
    show ("set_stmt" == "atom") = false from rfl,
    show ("set_stmt" == "call") = false from rfl, beq_self_eq_true, Bool.true_and,
    Bool.false_eq_true, ite_false, ite_true, kind, kindsAt, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, footUse]
  apply before_append
  apply before_append
  exact hit

theorem set_view_at {before after : List SPos}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some (.node "set_stmt" (s :: target :: rest)))
    (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
    (operand : (c.placesAt p target
      (!callsOut c.prm c.src (.node "set_stmt" (s :: target :: rest))))[h]? = some q) :
    ∃ b, c.view.accesses[(before.flatMap c.statementAccesses).length +
        (((setTargets c p s target rest).take h).flatMap (targetEntries c p)).length]? = some b ∧
      b.place = (regionAccess c p .write q).place ∧ b.own = (regionAccess c p .write q).own ∧
      b.defines = false ∧ b.use.writes = true := by
  obtain ⟨b, index, place, own, flag, mode⟩ := statement_entry_at positions stmt (set_target_at kind operand)
  obtain ⟨ordinary, write⟩ := target_flags c p q
  exact ⟨b, index, place, own, flag.trans ordinary, mode.trans write⟩

#print axioms set_view_at

end Kernel.CallProof
