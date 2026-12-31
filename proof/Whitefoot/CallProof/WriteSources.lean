module

public import Whitefoot.CallProof.WriteContributions
public import Whitefoot.DescribeProof.Forms.Selection
public import Whitefoot.Prelude.LinkedSource

/-! # Recover supplied contributions before footprint projection [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open Prelude

/-- Project just the selected declaration. No node-local contribution or
contract observation enters this check. -/
def projectedWrite (row : EffRow) (i : Nat) (name : String) (region : RowRegion) : Bool :=
  match row[i]? with
  | none => false
  | some e => decide (projectedRow [e] = some [(true, name, region)])

private theorem single_projection {α β : Type} {g : α → Option β} {a : α} {b : β}
    (single : [a].mapM g = some [b]) : g a = some b := by
  obtain ⟨v, atZero, result⟩ := (FormsProof.mapM_at single 0).1 a rfl
  have same : b = v := Option.some.inj atZero
  exact same.symm ▸ result

theorem projectedWrite_at {row : EffRow} {effects : List (Bool × String × RowRegion)}
    {i : Nat} {name : String} {region : RowRegion}
    (all : projectedRow row = some effects) (chosen : projectedWrite row i name region = true) :
    effects[i]? = some (true, name, region) := by
  unfold projectedWrite at chosen
  cases look : row[i]? with
  | none => simp [look] at chosen
  | some e =>
    rw [look] at chosen
    have single : projectedRow [e] = some [(true, name, region)] := of_decide_eq_true chosen
    unfold projectedRow at all single
    obtain ⟨v, index, projected⟩ := (FormsProof.mapM_at all i).1 e look
    exact index.trans (projected.symm.trans (single_projection single))

theorem linked_fields {fn : Fn Ty RelClause} {contract : Contract} {op : Option String}
    {consts : List String} {d : LinkedDecl}
    (link : linkedDecl fn contract op consts = some d) :
    projectedRow fn.boundary.row = some d.effects ∧
    d.params = fn.boundary.params.map fun p => (p.name, passedAs p, p.type) := by
  unfold linkedDecl at link
  obtain ⟨effects, row, checked⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp checked
  cases Option.some.inj result
  exact ⟨row, rfl⟩

theorem linkedWrite_at {fn : Fn Ty RelClause} {contract : Contract} {op : Option String}
    {consts : List String} {d : LinkedDecl} {i : Nat} {name : String} {region : RowRegion}
    (link : linkedDecl fn contract op consts = some d)
    (chosen : projectedWrite fn.boundary.row i name region = true) :
    d.effects[i]? = some (true, name, region) :=
  projectedWrite_at (linked_fields link).1 chosen

/-- The preceding entries may produce different numbers of accesses. -/
theorem flattened_at {α β : Type} {l : List α} {a : α} {b : β} {i h : Nat}
    (f : α → List β) (outer : l[i]? = some a) (inner : (f a)[h]? = some b) :
    (l.flatMap f)[((l.take i).flatMap f).length + h]? = some b := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp outer
  have parts : l = l.take i ++ a :: l.drop (i+1) := by
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have splitList := congrArg (List.flatMap f) parts
  rw [List.flatMap_append, List.flatMap_cons] at splitList
  rw [splitList, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp inner).1]
  exact inner

def linkedArgs (d : LinkedDecl) (n : Tree) : List (String × Tree) :=
  (d.params.zip (callArgs n.kids)).map fun (param, arg) => (param.1, arg.2)

def regionAccess (c : MemberCtx) (p : SPos) (u : Use) : Option ResolvedPlace → FootAccess SitePlace
  | some q => c.access p u q
  | none => { use := u, place := none }

def effectAccesses (c : MemberCtx) (p : SPos) (entry : Bool) (args : List (String × Tree)) :
    Bool × String × RowRegion → List (FootAccess SitePlace)
  | (writes, x, r) =>
    let targets := ((args.lookup x).map (c.referredPlaces p entry)).getD [none]
    (targets.map fun t => t.bind (c.selectedRegion r)).map
      (regionAccess c p (if writes then .write else .read))

theorem access_before_append {α : Type} {xs : List α} {a : α} {i : Nat}
    (hit : xs[i]? = some a) (ys : List α) : (xs ++ ys)[i]? = some a := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]

theorem linkedTarget_at {c : MemberCtx} {p : SPos} {entry : Bool} {n arg : Tree}
    {d : LinkedDecl} {i h : Nat} {name : String} {region : RowRegion} {target : Option ResolvedPlace}
    (instanceAtCall : c.linkedAt? n = some d)
    (effect : d.effects[i]? = some (true, name, region))
    (argAt : (linkedArgs d n).lookup name = some arg)
    (operand : (c.referredPlaces p entry arg)[h]? = some target) :
    (c.linkedRow p entry n)[((d.effects.take i).flatMap
      (effectAccesses c p entry (linkedArgs d n))).length + h]? =
        some (regionAccess c p .write (target.bind (c.selectedRegion region))) := by
  let give := effectAccesses c p entry (linkedArgs d n)
  have localHit : (give (true, name, region))[h]? =
      some (regionAccess c p .write (target.bind (c.selectedRegion region))) := by
    simp [give, effectAccesses, argAt, List.getElem?_map, operand]
  have hit := flattened_at give effect localHit
  unfold MemberCtx.linkedRow
  rw [instanceAtCall]
  dsimp only
  apply access_before_append
  exact hit

#print axioms linkedWrite_at
#print axioms linkedTarget_at

end Kernel.CallProof
