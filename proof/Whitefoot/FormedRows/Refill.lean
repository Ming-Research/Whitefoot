module

public import Whitefoot.FormedRows.Expressions

/-! # Expression shape after replacing the operands of a part move -/

@[expose] public section


namespace Kernel.FormedRows

theorem filled {p : Tree → Bool} {xs ys : List Tree} {P : Tree → Prop}
    (orig : ∀ x ∈ xs.filter p, P x) (new : ∀ y ∈ ys, P y) :
    ∀ x ∈ (refill p xs ys).filter p, P x := by
  induction xs generalizing ys with
  | nil => exact orig
  | cons a xs ih =>
    cases ys with
    | nil => exact orig
    | cons b ys =>
      have tail : ∀ x ∈ xs.filter p, P x := by
        intro x hx
        obtain ⟨mem, ok⟩ := List.mem_filter.mp hx
        exact orig x (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ mem, ok⟩)
      intro x hx
      obtain ⟨mem, ok⟩ := List.mem_filter.mp hx
      rw [refill] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | rest
        · exact new _ List.mem_cons_self
        exact ih tail (fun y hy => new y (List.mem_cons_of_mem _ hy)) x (List.mem_filter.mpr ⟨rest, ok⟩)
      · rcases List.mem_cons.mp mem with rfl | rest
        · contradiction
        exact ih tail new x (List.mem_filter.mpr ⟨rest, ok⟩)

variable {fuel : Nat} {ops : List Tree}

def replaceArgs (ops : List Tree) (k : Tree) : Tree :=
  if k.prod == "atom_list" then .node k.prod (refill (·.prod == "atom") k.kids ops)
  else if k.prod == "fieldinit_list" then
    let inits := ((k.kids.filter (·.prod == "fieldinit")).zip ops).map fun (i, a) =>
      Tree.node i.prod (i.kids.dropLast ++ [a])
    .node k.prod (refill (·.prod == "fieldinit") k.kids inits)
  else k

private theorem replace_prod (ops : List Tree) (k : Tree) : (replaceArgs ops k).prod = k.prod := by
  unfold replaceArgs
  split
  · rfl
  split <;> rfl

theorem CallShape.replace {ck} (h : CallShape fuel ck) (args : Atoms fuel ops) :
    CallShape fuel (ck.map (replaceArgs ops)) := by
  constructor
  · obtain ⟨c, found⟩ := h.callee
    rw [List.find?_map]
    simp only [Function.comp_def, replace_prod, found, Option.map_some]
    exact ⟨_, rfl⟩
  · intro ks mem
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
    have name := (replace_prod ops k).symm.trans (congrArg Tree.prod eq)
    cases k with
    | leaf => simp [Tree.prod] at name
    | node p js =>
      change p = "atom_list" at name
      subst p
      simp [replaceArgs, Tree.prod, Tree.kids] at eq
      subst ks
      exact filled (h.positional js hk) args
  · intro ks mem
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
    have name := (replace_prod ops k).symm.trans (congrArg Tree.prod eq)
    cases k with
    | leaf => simp [Tree.prod] at name
    | node p js =>
      change p = "fieldinit_list" at name
      subst p
      simp [replaceArgs, Tree.prod, Tree.kids] at eq
      subst ks
      apply filled (h.named js hk)
      intro i hi
      obtain ⟨⟨f, a⟩, pair, rfl⟩ := List.mem_map.mp hi
      obtain ⟨n, c, b, rfl, _⟩ := h.named js hk f (List.of_mem_zip pair).1
      exact ⟨n, c, a, rfl, args a (List.of_mem_zip pair).2⟩

theorem Expression.operands {e} (h : Expression fuel e) : Atoms fuel (operandsOf e) := by
  cases h with
  | atom arg =>
    intro a mem
    cases List.mem_singleton.mp mem
    exact arg
  | infixOp _ l r =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact l
    cases List.mem_singleton.mp rest
    exact r
  | truth _ args => exact args
  | call call => exact call.args

theorem Expression.replace {e} (h : Expression fuel e) (args : Atoms fuel ops)
    (len : ops.length = (operandsOf e).length) : Expression fuel (withOperands e ops) := by
  cases h with
  | atom arg =>
    change ops.length = 1 at len
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
    have held := args a List.mem_cons_self
    obtain ⟨_, rfl⟩ := held.shape.node
    exact .atom held
  | infixOp op l r =>
    change ops.length = 2 at len
    cases ops with
    | nil => cases len
    | cons a rest =>
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj len)
      exact .infixOp op (args a List.mem_cons_self) (args b (by simp))
  | truth row orig => exact .truth row (filled orig args)
  | call call => exact .call (call.replace args)

end Kernel.FormedRows
