import Whitefoot.DescribeProof.BlockBindings
import Whitefoot.DescribeProof.BodyEdges

/-!
# The successor of a delivery leaving an atomic block (part L8, #2187)

If the successor of the enclosing initializer is outside the atomic
block, the initializer itself is outside. Its successor has a shorter
position than the atomic statement, so even the bindings of a block
opened at that successor cannot include the atomic block's bindings.
-/

namespace Kernel.DescribeProof.BlockBindings

open OwedJoins _root_.Kernel.DescribeProof.Formed

variable {body : List Tree} {pos a q : SPos} {s : Tree} {x : String} {target : Arrival}

theorem outside_short (at_ : stmtAt body pos = some s) (around : atomicAround body pos = some a)
    (init : enclosingInit body pos = some (q, x)) (next : followingWith body q = some target)
    (leaves : leavesAtomic body pos target.1.1 target.1.2 = true) :
    target.1.1.length ≤ q.length ∧ q.length < a.length := by
  obtain ⟨prod, under⟩ := around_under at_ around
  obtain ⟨_, t, v, found, value⟩ := enclosingInit_mem init
  have outer := enclosingInit_under init
  have odd := stmtAt_length _ _ _ found
  obtain ⟨u, au, kind⟩ := Option.map_eq_some_iff.mp (show (stmtAt body a).map (·.stmt.prod) = some "atomic_stmt" from prod)
  have oddA := stmtAt_length _ _ _ au
  refine ⟨(next_past found next).1, ?_⟩
  apply Nat.lt_of_not_ge
  intro le
  have diff : q.length ≠ a.length := by
    intro eq
    have ap := (List.prefix_append a [0]).trans under
    have same := (List.prefix_of_prefix_length_le outer ap (Nat.le_of_eq eq)).eq_of_length eq
    subst q
    rw [au] at found
    cases found
    simp [valueForm?, kind] at value
  have deep := List.prefix_of_prefix_length_le under (outer : q <+: pos)
    (by rw [List.length_append, List.length_singleton]; omega)
  have up : a ++ [0] <+: q.dropLast :=
    List.prefix_of_prefix_length_le deep (List.dropLast_prefix _) (by
      rw [List.length_append, List.length_singleton, List.length_dropLast]; omega)
  have stays := resume_inside prod oddA _ _ _ _ target (by rw [List.length_dropLast]; omega) up next
  unfold leavesAtomic at leaves
  rw [around] at leaves
  rcases stays with ⟨pre, lt⟩ | eq
  · have inside : inBlock (a ++ [0]) target.1.1 = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt, beq_iff_eq.mpr (List.prefix_iff_eq_take.mp pre).symm⟩
    simp [inside] at leaves
  · simp [eq] at leaves

private theorem low (body : List Tree) : ∀ fuel here b i r,
    resumeCore body fuel here b i = some r → r.1.2 < 8 ∧ r.1.2 ≠ 4 := by
  intro fuel
  induction fuel with
  | zero => intro here b i r h; cases h
  | succ fuel ih =>
    intro here b i r h
    cases block : blockAt body b with
    | none => simp [resumeCore, block] at h
    | some ss =>
      rcases resume_step block h with ⟨_, _, ph | ph⟩ | ⟨_, _, _, rest⟩
      · rw [ph]; decide
      · rw [ph]; decide
      rcases rest with ⟨_, eq⟩ | ⟨_, _, t, step, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, t, step, eq⟩
      · rw [eq]; dsimp only; decide
      · rw [← eq]; exact ih _ _ _ t step
      · rw [eq]; dsimp only; decide
      · rw [eq]; dsimp only; decide
      · rw [← eq]; exact ih _ _ _ t step

variable {f : SourceFn} {p : SPos}

private theorem shorter (ne : p ≠ []) (nz : q ≠ []) (lt : q.length < p.length) (y : String) :
    binderName y q ≠ binderName x p := by
  intro eq
  have same := JoinEdges.binder_position nz ne eq
  rw [same] at lt
  omega

private theorem scope_short (ne : p ≠ []) (even : p.length % 2 = 0) (local_ : binderName x p ∉ f.params)
    (nz : q ≠ []) (lt : q.length + 1 < p.length) (phase : Nat) :
    binderName x p ∉ scopeOfPoint f q phase := by
  have small := shorter (x := x) ne nz (Nat.lt_of_succ_lt lt)
  have bound : ∀ t, binderName x p ∉ (boundIn t 0 (q ++ [0])).map Prod.snd := by
    intro t mem
    obtain ⟨_, m, eq⟩ := List.mem_map.mp mem
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp m
    exact shorter ne (q := q ++ [0]) (by simp) (by simpa using lt) y eq
  intro mem
  unfold scopeOfPoint at mem
  dsimp only at mem
  rcases List.mem_append.mp mem with own | old
  · split at own
    · split at own
      · rcases List.mem_append.mp own with h | h
        · exact bound _ h
        · rcases List.mem_cons.mp h with eq | h
          · exact small "#upper" eq.symm
          · exact small "#lower" (List.mem_singleton.mp h).symm
      · split at own
        · exact bound _ own
        · obtain ⟨y, _, eq⟩ := List.mem_map.mp own
          exact small y eq
    · cases own
  · have := (before_under ne even local_ old).length_le
    omega

private theorem site_short (ne : p ≠ []) (even : p.length % 2 = 0) (local_ : binderName x p ∉ f.params)
    (nz : q ≠ []) (lt : q.length + 1 < p.length) (y : String) :
    binderName x p ∉ siteScope f q y := by
  have short (i : Nat) : (q.dropLast ++ [i]).length + 1 < p.length := by
    have := List.length_pos_iff.mpr nz
    rw [List.length_append, List.length_singleton, List.length_dropLast]
    omega
  unfold siteScope
  dsimp only
  split
  · simp
  · split
    · rename_i j _
      intro mem
      have := (before_under ne even local_ mem).length_le
      have := short j
      omega
    · exact scope_short ne even local_ (by simp) (short _) 0

theorem absent_after (ne : p ≠ []) (even : p.length % 2 = 0) (local_ : binderName x p ∉ f.params)
    (runs : Runnable f.body q) (next : followingWith f.body q = some target)
    (lt : target.1.1.length + 1 < p.length) :
    binderName x p ∉ (if target.1.2 == 0 then
      match posInfo f target.1.1 with
      | some i => i.here.filter fun b => !((bindsAfter i.stmt).map (binderName · target.1.1)).contains b
      | none => rootsBefore f target.1.1
    else pointScopeBy posInfo f target.1.1 target.1.2) := by
  obtain ⟨t, found, _⟩ := (following_good runs next).2
  have nz : target.1.1 ≠ [] := by intro eq; rw [eq] at found; cases found
  have scope := scope_short ne even local_ nz lt
  obtain ⟨small, four⟩ := low f.body _ _ _ _ target next
  split
  · simp only [posInfo, found, Option.map_some]
    exact fun mem => scope 0 (List.mem_filter.mp mem).1
  · have early : ¬leavePhase 0 ≤ target.1.2 := by unfold leavePhase; omega
    have no : [4, 9, 12, 13, 14].contains target.1.2 = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have mem := List.contains_iff_mem.mp yes
      simp at mem
      omega
    unfold pointScopeBy
    simp only [early, no, Bool.false_eq_true, ↓reduceIte, posInfo, found, Option.map_some]
    split
    · split
      · exact site_short ne even local_ nz lt _
      · simp
    · split <;> exact scope _

end Kernel.DescribeProof.BlockBindings
