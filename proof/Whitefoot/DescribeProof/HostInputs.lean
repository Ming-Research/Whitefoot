module

public import Whitefoot.DescribeProof.HostPassed

/-!
# The operands of a host call from the control and the last event (#2192, #2385)

The control retains the owned arguments. The last event of the row fixes the
references, read-only ones and empty ranges among them. Given the mode of each
parameter, the two determine the whole list.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

def ownedInputs (hs : List Held) : List Owned :=
  hs.filterMap fun | .owned w => some w | _ => none

def referenceInputs (hs : List Held) : List Held :=
  hs.filter (·.targets.isSome)

/-- The control retains all owned values. Once the positions of the
references are known, only the references themselves remain to compare. -/
private theorem reassemble {xs ys : List Held}
    (modes : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (owned : ownedInputs xs = ownedInputs ys)
    (refs : referenceInputs xs = referenceInputs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using modes.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at modes
    | cons y ys =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at modes
      obtain ⟨kind, tail⟩ := modes
      have same : x = y := by
        cases x <;> cases y <;> simp [Held.targets, ownedInputs, referenceInputs] at kind owned refs ⊢
        all_goals first | exact owned.1 | exact refs.1
      subst y
      apply congrArg (List.cons x)
      apply ih tail
      · cases x <;> simpa [ownedInputs] using owned
      · cases x <;> simpa [referenceInputs, Held.targets] using refs

private theorem ordered_references {xs ys : List Held}
    (flags : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (same : ∀ (i : Nat) u v, xs[i]? = some u → ys[i]? = some v →
      u.targets.isSome = true → v.targets.isSome = true → u = v) :
    referenceInputs xs = referenceInputs ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := by simpa using flags.symm
    rw [eq]
  | cons x xs ih =>
    cases ys with
    | nil => simp at flags
    | cons y ys =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at flags
      have tail := ih flags.2 (fun i u v => same (i + 1) u v)
      unfold referenceInputs at tail ⊢
      by_cases ref : x.targets.isSome = true
      · have eq := same 0 x y rfl rfl ref (flags.1.symm.trans ref)
        subst y
        simp [ref, tail]
      · have other : y.targets.isSome ≠ true := fun yes => ref (flags.1.trans yes)
        simp [ref, other, tail]

/-- Two valuations of a row agree on all arguments when the control
fixes their owned inputs and one last event fixes their reference slots. -/
theorem same_host_inputs {xs ys checked : List Held}
    (flags : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (owned : ownedInputs xs = ownedInputs ys)
    (left : ∀ (i : Nat) u, xs[i]? = some u → u.targets.isSome = true → checked[i]? = some u)
    (right : ∀ (i : Nat) u, ys[i]? = some u → u.targets.isSome = true → checked[i]? = some u) :
    xs = ys := by
  refine reassemble flags owned (ordered_references flags ?_)
  intro i u v x y ref other
  exact Option.some.inj ((left i u x ref).symm.trans (right i v y other))

end Kernel.DescribeProof.HostCalls
