import Whitefoot.Walk

/-!
# A walk split at a depth

The kernel's check of one walk (`walk`, `Walk.lean`) holds every machine the
walk passes at once, and a walk of a few thousand machines with a heavy test
at each can need more memory than a proof build has. `walkTop` walks a
machine to a depth `d` as `walk` does, carrying nothing, and at depth `d`
asks only that the path of successor indices that reached the machine be in a
list; with a walk of the machine each listed path names (`machineAt`,
`walkAt`) with the steps left, it gives the whole walk (`walk_of_split_at`).
The top and each subtree are then theorems of their own, each a kernel check
of its own. `pathsAt` computes the paths at a depth; nothing rests on it, as
the top's check asks every path it meets to be listed.

Nothing here formalizes a sentence of the specification: it is proof
machinery over `Walk.lean`.
-/

namespace Kernel

variable {C P : Type} [Code C P]

/-- The machine reached from `m` by taking, for each index of the path in
turn, that successor (`nextMachines`); `none` where an index is out of
range. -/
def machineAt (c : C) (env : Env) : List Nat → Machine P → Option (Machine P)
  | [], m => some m
  | i :: p, m =>
    match (nextMachines c env m)[i]? with
    | some m' => machineAt c env p m'
    | none => none

/-- The walk from `m` with nothing carried (`walk`), down to depth `d`: each
machine above depth `d` passes `node`, each machine where no strand has a
step passes `leaf`, and each machine at depth `d` is reached by a path that,
after `pre`, is in `done`. -/
def walkTop (c : C) (env : Env) (node : Machine P → Bool) (leaf : Unit → Machine P → Bool)
    (done : List (List Nat)) : Nat → List Nat → Machine P → Bool
  | 0, pre, _ => decide (pre ∈ done)
  | d + 1, pre, m =>
    node m &&
      if (nextMachines c env m).isEmpty then leaf () m
      else (List.range (nextMachines c env m).length).all fun i =>
        match (nextMachines c env m)[i]? with
        | some m' => walkTop c env node leaf done d (pre ++ [i]) m'
        | none => true

/-- The walk with nothing carried and `n` steps of the machine the path `p`
names from `m`; false where it names none. -/
def walkAt (c : C) (env : Env) (node : Machine P → Bool) (leaf : Unit → Machine P → Bool) (n : Nat)
    (m : Machine P) (p : List Nat) : Bool :=
  match machineAt c env p m with
  | some m' => walk c env node (fun _ _ => ()) leaf n () m'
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

variable {c : C} {env : Env} {node : Machine P → Bool} {leaf : Unit → Machine P → Bool}

/-- A true top walk to depth `d`, with a true walk of `n` steps from each
machine at depth `d` whose path is listed, is a true walk of `n + d` steps. -/
theorem walk_of_split {done : List (List Nat)} {n : Nat} :
    ∀ (d : Nat) (pre : List Nat) (m : Machine P),
      walkTop c env node leaf done d pre m = true →
      (∀ p m', pre ++ p ∈ done → machineAt c env p m = some m' →
        walk c env node (fun _ _ => ()) leaf n () m' = true) →
      walk c env node (fun _ _ => ()) leaf (n + d) () m = true
  | 0, pre, m, ht, hs => by
    have hmem : pre ∈ done := by simpa [walkTop] using ht
    exact hs [] m (by simpa using hmem) rfl
  | d + 1, pre, m, ht, hs => by
    rw [show n + (d + 1) = (n + d) + 1 by omega, walk_succ]
    simp only [walkTop, Bool.and_eq_true] at ht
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
      exact walk_of_split d (pre ++ [i]) m' h1 fun p m'' hp hm =>
        hs (i :: p) m'' (by simpa using hp) (by simp only [machineAt, hi]; exact hm)

/-- A true top walk from `m` to depth `d`, with a true walk of `n` steps from
the machine each listed path names, is a true walk of `n + d` steps from
`m`. -/
theorem walk_of_split_at {done : List (List Nat)} {n d : Nat} {m : Machine P}
    (ht : walkTop c env node leaf done d [] m = true)
    (hs : ∀ p ∈ done, walkAt c env node leaf n m p = true) :
    walk c env node (fun _ _ => ()) leaf (n + d) () m = true :=
  walk_of_split d [] m ht fun p m' hp hm => by
    have h := hs p (by simpa using hp)
    unfold walkAt at h
    rw [hm] at h
    exact h

end Kernel
