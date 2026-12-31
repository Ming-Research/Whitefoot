module

public import Whitefoot.Walk

/-!
# A walk split at a depth

The kernel's check of one walk (`walk`, `Walk.lean`) holds every machine the
walk passes at once, and a walk of a few thousand machines with a heavy test
at each can need more memory than a proof build has. `walkTop` walks a
machine to a depth `d` as `walk` does, and `pathsAt` lists the paths of
successor indices that reach the machines at depth `d`. With a walk of the
machine each path names (`machineAt`, `walkAt`), with what the walk carries
there and the steps left, they give the whole walk (`walk_of_split_at`). The
top and each subtree, or each part of the list (`walkPart`), are then theorems
of their own, each a kernel check of its own.

Nothing here formalizes a sentence of the specification: it is proof
machinery over `Walk.lean`.
-/

@[expose] public section


namespace Kernel

variable {C P α : Type} [Code C P]

/-- The machine reached from `m` by taking, for each index of the path in
turn, that successor (`nextMachines`), with what a walk carries to it from
`a`; `none` where an index is out of range. -/
def machineAt (c : C) (env : Env) (carry : α → Machine P → α) : List Nat → α → Machine P → Option (α × Machine P)
  | [], a, m => some (a, m)
  | i :: p, a, m =>
    match (nextMachines c env m)[i]? with
    | some m' => machineAt c env carry p (carry a m') m'
    | none => none

/-- The walk from `m` (`walk`), down to depth `d`: each machine above depth
`d` passes `node`, and each machine there where no strand has a step passes
`leaf`. -/
def walkTop (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) : Nat → α → Machine P → Bool
  | 0, _, _ => true
  | d + 1, a, m =>
    node m &&
      if (nextMachines c env m).isEmpty then leaf a m
      else (nextMachines c env m).all fun m' => walkTop c env node carry leaf d (carry a m') m'

/-- The walk with `n` steps of the machine the path `p` names from `m`; false
where it names none. -/
def walkAt (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) (n : Nat) (a : α) (m : Machine P) (p : List Nat) : Bool :=
  match machineAt c env carry p a m with
  | some (a', m') => walk c env node carry leaf n a' m'
  | none => false

/-- Part `k` of `n` about equal parts of the list, one after another: the walk
at each of its paths. -/
def walkPart (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) (steps : Nat) (a : α) (m : Machine P) (paths : List (List Nat)) (n k : Nat) :
    Bool :=
  let len := paths.length / n + 1
  ((paths.drop (k * len)).take len).all (walkAt c env node carry leaf steps a m)

/-- The paths of the machines at depth `d` from `m`, in the order the walk
meets them. -/
def pathsAt (c : C) (env : Env) : Nat → Machine P → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m =>
    (List.range (nextMachines c env m).length).flatMap fun i =>
      match (nextMachines c env m)[i]? with
      | some m' => (pathsAt c env d m').map (i :: ·)
      | none => []

/-- The check of a walk's top: `walkTop`, and that `paths` lists the machines
at depth `d`. -/
def walkTopWith (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) (paths : List (List Nat)) (d : Nat) (a : α) (m : Machine P) : Bool :=
  walkTop c env node carry leaf d a m && decide (pathsAt c env d m = paths)

variable {c : C} {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α} {leaf : α → Machine P → Bool}

/-- A true top walk to depth `d`, with a true walk of `n` steps from the
machine each path of depth `d` names, is a true walk of `n + d` steps. -/
theorem walk_of_split {n : Nat} :
    ∀ (d : Nat) (a : α) (m : Machine P),
      walkTop c env node carry leaf d a m = true →
      (∀ p ∈ pathsAt c env d m, ∀ a' m', machineAt c env carry p a m = some (a', m') →
        walk c env node carry leaf n a' m' = true) →
      walk c env node carry leaf (n + d) a m = true
  | 0, a, m, _, hs => hs [] (List.mem_singleton.mpr rfl) a m rfl
  | d + 1, a, m, ht, hs => by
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
      refine walk_of_split d (carry a m') m' (hrest m' hm') fun p hp a'' m'' hm =>
        hs (i :: p) ?_ a'' m'' (by simp only [machineAt, hi]; exact hm)
      unfold pathsAt
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩
      simp only [hi]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩

/-- A true check of the top from `m` to depth `d`, with a true walk of `n`
steps from the machine each listed path names, is a true walk of `n + d` steps
from `m`. -/
theorem walk_of_split_at {paths : List (List Nat)} {n d : Nat} {a : α} {m : Machine P}
    (ht : walkTopWith c env node carry leaf paths d a m = true)
    (hs : ∀ p ∈ paths, walkAt c env node carry leaf n a m p = true) :
    walk c env node carry leaf (n + d) a m = true := by
  obtain ⟨top, listed⟩ := Bool.and_eq_true_iff.mp ht
  refine walk_of_split d a m top fun p hp a' m' hm => ?_
  have h := hs p (of_decide_eq_true listed ▸ hp)
  unfold walkAt at h
  rw [hm] at h
  exact h

/-- Where every part is true, the walk of each listed path is. -/
theorem walkAt_of_parts {paths : List (List Nat)} {steps n : Nat} {a : α} {m : Machine P} (pos : 0 < n)
    (hs : ∀ k, k < n → walkPart c env node carry leaf steps a m paths n k = true) :
    ∀ p ∈ paths, walkAt c env node carry leaf steps a m p = true := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < paths.length := (List.getElem?_eq_some_iff.mp hi).1
  unfold walkPart at hs
  generalize hl : paths.length / n + 1 = len at hs
  have len_pos : 0 < len := by rw [← hl]; exact Nat.succ_pos _
  have below : i < n * len := by
    have whole := Nat.div_add_mod paths.length n
    have rest := Nat.mod_lt paths.length pos
    rw [← hl, Nat.mul_add, Nat.mul_one]
    omega
  have part : i / len < n := (Nat.div_lt_iff_lt_mul len_pos).mpr below
  have place : i / len * len + i % len = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i len
  apply List.all_eq_true.mp (hs _ part)
  apply List.mem_iff_getElem?.mpr
  refine ⟨i % len, ?_⟩
  rw [List.getElem?_take, ite_eq_left (Nat.mod_lt _ len_pos), List.getElem?_drop, place]
  exact hi

end Kernel
