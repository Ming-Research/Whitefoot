import Whitefoot.Walk

/-!
# A walk split at a depth

The kernel's check of one walk (`walk`, `Walk.lean`) holds every machine the
walk passes at once, and a walk of a few thousand machines with a heavy test
at each can need more memory than a proof build has. `walkTopWith` walks a
machine to a depth `d` as `walk` does. At depth `d` it checks membership
of the path of successor indices in a list. Each `walkAtWith` follows one
listed path and resumes with the machine and value carried to that point.
Together they give the whole walk (`walk_of_split_at_with`). The walks
that carry nothing use the specialization to `Unit` (`walk_of_split_at`).
The top and each subtree are then theorems of their own, each a kernel check
of its own. `pathsAt` computes the paths at a depth; nothing rests on it, as
the top's check asks every path it meets to be listed.

Nothing here formalizes a sentence of the specification: it is proof
machinery over `Walk.lean`.
-/

namespace Kernel

variable {C P α : Type} [Code C P]

/-- The machine and value reached by following the successor indices in
order. An out-of-range index gives no result. -/
def machineAt (c : C) (env : Env) (carry : α → Machine P → α) :
    List Nat → α → Machine P → Option (α × Machine P)
  | [], a, m => some (a, m)
  | i :: p, a, m =>
    match (nextMachines c env m)[i]? with
    | some m' => machineAt c env carry p (carry a m') m'
    | none => none

/-- The walk from `m` down to depth `d`. Each
machine above depth `d` passes `node`, each machine where no strand has a
step passes `leaf`, and each machine at depth `d` is reached by a path that,
after `pre`, is in `done`. -/
def walkTopWith (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) (done : List (List Nat)) : Nat → List Nat → α → Machine P → Bool
  | 0, pre, _, _ => decide (pre ∈ done)
  | d + 1, pre, a, m =>
    node m &&
      if (nextMachines c env m).isEmpty then leaf a m
      else (List.range (nextMachines c env m).length).all fun i =>
        match (nextMachines c env m)[i]? with
        | some m' => walkTopWith c env node carry leaf done d (pre ++ [i]) (carry a m') m'
        | none => true

/-- Resume with `n` steps left and the value carried along `p`. -/
def walkAtWith (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) (n : Nat) (a : α) (m : Machine P) (p : List Nat) : Bool :=
  match machineAt c env carry p a m with
  | some (a', m') => walk c env node carry leaf n a' m'
  | none => false

/-- The paths of the machines at depth `d` from `m`, in the order the walk
meets them. -/
def pathsAt (c : C) (env : Env) : Nat → Machine P → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m =>
    (List.range (nextMachines c env m).length).flatMap fun i =>
      match (nextMachines c env m)[i]? with
      | some m' => (pathsAt c env d m').map (i :: ·)
      | none => []

variable {c : C} {env : Env} {node : Machine P → Bool}
  {carry : α → Machine P → α} {leaf : α → Machine P → Bool}

/-- A true top walk to depth `d`, with a true walk of `n` steps from each
machine at depth `d` whose path is listed, is a true walk of `n + d` steps. -/
theorem walk_of_split {done : List (List Nat)} {n : Nat} :
    ∀ (d : Nat) (pre : List Nat) (a : α) (m : Machine P),
      walkTopWith c env node carry leaf done d pre a m = true →
      (∀ p a' m', pre ++ p ∈ done → machineAt c env carry p a m = some (a', m') →
        walk c env node carry leaf n a' m' = true) →
      walk c env node carry leaf (n + d) a m = true
  | 0, pre, a, m, ht, hs => by
    have hmem : pre ∈ done := by simpa [walkTopWith] using ht
    exact hs [] a m (by simpa using hmem) rfl
  | d + 1, pre, a, m, ht, hs => by
    rw [show n + (d + 1) = (n + d) + 1 by omega, walk_succ]
    simp only [walkTopWith, Bool.and_eq_true] at ht
    obtain ⟨hn, hrest⟩ := ht
    simp only [Bool.and_eq_true]
    refine ⟨hn, ?_⟩
    by_cases he : (nextMachines c env m).isEmpty = true
    · rw [ite_eq_left he] at hrest ⊢
      exact hrest
    · rw [ite_eq_right he] at hrest ⊢
      rw [List.all_eq_true] at hrest ⊢
      intro m' hm'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm'
      have hlt : i < (nextMachines c env m).length := (List.getElem?_eq_some_iff.mp hi).1
      have h1 := hrest i (List.mem_range.mpr hlt)
      simp only [hi] at h1
      exact walk_of_split d (pre ++ [i]) (carry a m') m' h1 fun p a'' m'' hp hm =>
        hs (i :: p) a'' m'' (by simpa using hp) (by simp only [machineAt, hi]; exact hm)

/-- A true top walk from `m` to depth `d`, with a true walk of `n` steps from
the machine each listed path names, is a true walk of `n + d` steps from
`m`. -/
theorem walk_of_split_at_with {done : List (List Nat)} {n d : Nat} {a : α} {m : Machine P}
    (ht : walkTopWith c env node carry leaf done d [] a m = true)
    (hs : ∀ p ∈ done, walkAtWith c env node carry leaf n a m p = true) :
    walk c env node carry leaf (n + d) a m = true :=
  walk_of_split d [] a m ht fun p a' m' hp hm => by
    have h := hs p (by simpa using hp)
    unfold walkAtWith at h
    rw [hm] at h
    exact h

/-- The top of a walk with no carried data. -/
def walkTop (c : C) (env : Env) (node : Machine P → Bool) (leaf : Unit → Machine P → Bool)
    (done : List (List Nat)) (d : Nat) (pre : List Nat) : Machine P → Bool :=
  walkTopWith c env node (fun _ _ => ()) leaf done d pre ()

/-- One subtree of a walk with no carried data. -/
def walkAt (c : C) (env : Env) (node : Machine P → Bool) (leaf : Unit → Machine P → Bool) (n : Nat) :
    Machine P → List Nat → Bool :=
  walkAtWith c env node (fun _ _ => ()) leaf n ()

theorem walk_of_split_at {leaf : Unit → Machine P → Bool} {done : List (List Nat)} {n d : Nat} {m : Machine P}
    (ht : walkTop c env node leaf done d [] m = true)
    (hs : ∀ p ∈ done, walkAt c env node leaf n m p = true) :
    walk c env node (fun _ _ => ()) leaf (n + d) () m = true :=
  walk_of_split_at_with (carry := fun _ _ => ()) (a := ()) (done := done) (d := d) (n := n) ht hs

end Kernel
