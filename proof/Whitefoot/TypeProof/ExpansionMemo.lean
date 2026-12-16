import Whitefoot.TypeProof.FullArguments

/-! # The memo for expansion through binding entries

The newest record for a key either marks a declaration on the current
path or gives its complete result. On this path every further visit to
a binding must pass through an entry's function argument list.
-/

namespace Kernel.L3.ExpansionMemo

open Modules (DeclRef DeclView TyW)

def kindName : Kind → String
  | .ty => "type"
  | .const => "const"
  | .fn => "fn"

/-- All three observations the checker makes of an expansion. -/
structure Projects (as : List XArg) (xs : List Argument) : Prop where
  types : XArg.types as = typeParts xs
  consts : XArg.consts as = constants xs
  kinds : as.map XArg.kind = xs.map (fun a => kindName a.kind)

def Resolved (as : List XArg) : Prop :=
  ∀ a ∈ as, ∀ q ws, a ≠ .raw q ws

structure Done (as : List XArg) (xs : List Argument) : Prop extends Projects as xs where
  resolved : Resolved as

variable {sc src : NameScope} {stack : List BindingKey} {m : BindingMemo}
  {r : DeclRef} {b : DeclView} {k : BindingKey} {d : Nat}
  {ws : List TyW} {xs ys : List Argument} {as bs : List XArg}

private theorem types_append (xs ys : List Argument) :
    typeParts (xs ++ ys) = typeParts xs ++ typeParts ys := by
  induction xs <;> simp [typeParts, *, List.append_assoc]

theorem Projects.append (a : Projects as xs) (b : Projects bs ys) :
    Projects (as ++ bs) (xs ++ ys) := by
  obtain ⟨ta, ca, ka⟩ := a
  obtain ⟨tb, cb, kb⟩ := b
  constructor
  · unfold XArg.types at *
    rw [List.filterMap_append, ta, tb, types_append]
  · unfold XArg.consts constants at *
    rw [List.filterMap_append, List.filterMap_append, ca, cb]
  · rw [List.map_append, List.map_append, ka, kb]

theorem Done.append (a : Done as xs) (b : Done bs ys) : Done (as ++ bs) (xs ++ ys) := by
  refine ⟨a.toProjects.append b.toProjects, ?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (a.resolved x) (b.resolved x)

theorem Done.nil : Done [] [] := ⟨⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩

/-- Identifying the two lists a binding supplies does not need any
assumption about the surrounding inventory. -/
def Body (sc : NameScope) (k : BindingKey) (xs : List Argument) : Prop :=
  ∃ src target items args es, scopeOf sc k.ref k.decl = some src ∧
    k.decl.bindsTo = some (target, items) ∧
    Expands src none (k.decl.sitesAt 0 0 k.decl.site).argument items args ∧
    Expands src none k.decl.site (k.decl.entries.map entryItem) es ∧ xs = args ++ es

theorem Body.unique (h : Body sc k xs) (g : Body sc k ys) : xs = ys := by
  obtain ⟨src, q, items, args, es, loc, target, a, e, rfl⟩ := h
  obtain ⟨src', q', items', args', es', loc', target', a', e', rfl⟩ := g
  rw [loc] at loc'
  cases loc'
  rw [target] at target'
  cases target'
  rw [expands_functional a a', expands_functional e e']

/-- Depth counts declarations, independently of the nesting of raw
function arguments in their token lists. -/
structure Path (sc : NameScope) (stack : List BindingKey) (d : Nat) : Prop where
  unique : stack.Nodup
  covered : stack ⊆ FullArguments.bindingKeys sc.p
  bound : stack.length + d = bindingBound sc.p + 1

theorem Path.start (sc : NameScope) : Path sc [] (bindingBound sc.p + 1) :=
  ⟨by simp, by simp, by simp⟩

theorem Path.positive (h : Path sc stack d) : 0 < d := by
  have count := h.unique.length_le_of_subset h.covered
  rw [FullArguments.bindingKeys_length] at count
  have := h.bound
  omega

theorem Path.enter (h : Path sc stack (d + 1)) (loc : scopeOf sc r b = some src)
    (fresh : BindingKey.mk r b ∉ stack) : Path src (⟨r, b⟩ :: stack) d := by
  have eq : src.p = sc.p := by
    obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.unique⟩, ?_, ?_⟩
  · rw [eq]
    intro key mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact FullArguments.bindingKeys_mem loc
    · exact h.covered old
  · rw [eq, List.length_cons]
    have := h.bound
    omega

mutual
private def weight : Argument → Nat
  | .function _ xs => nodes xs + 1
  | _ => 0

private def nodes : List Argument → Nat
  | [] => 0
  | a :: xs => weight a + nodes xs
end

private theorem nodes_append (xs ys : List Argument) :
    nodes (xs ++ ys) = nodes xs + nodes ys := by
  induction xs <;> simp [nodes, *, Nat.add_assoc]

/-- At equality only a list of function tokens can be read. In particular
a binding name cannot itself have the weight of a pending declaration.
This also admits the empty list of entries of a zero-member interface. -/
def Room (sc : NameScope) (stack : List BindingKey) (ws : List TyW) (xs : List Argument) : Prop :=
  ∀ k ∈ stack, ∀ ys, Body sc k ys → nodes xs ≤ nodes ys ∧
    (nodes xs = nodes ys → ∀ w ∈ ws, ∃ q n rest, w = .fnArg q n :: rest)

theorem Room.start (sc : NameScope) (ws : List TyW) (xs : List Argument) : Room sc [] ws xs :=
  fun _ h => nomatch h

theorem Room.split {w : TyW} (h : Room sc stack (w :: ws) (xs ++ ys)) :
    Room sc stack [w] xs ∧ Room sc stack ws ys := by
  constructor
  · intro k mem zs body
    obtain ⟨le, all⟩ := h k mem zs body
    rw [nodes_append] at le all
    refine ⟨by omega, ?_⟩
    intro eq t ht
    obtain rfl := List.mem_singleton.mp ht
    exact all (by omega) _ List.mem_cons_self
  · intro k mem zs body
    obtain ⟨le, all⟩ := h k mem zs body
    rw [nodes_append] at le all
    exact ⟨by omega, fun eq t ht => all (by omega) t (List.mem_cons_of_mem _ ht)⟩

theorem Room.function {w : TyW} (h : Room sc stack [w] [.function r xs]) :
    Room sc stack ws xs := by
  intro k mem ys body
  have le := (h k mem ys body).1
  simp only [nodes, weight, Nat.add_zero] at le
  exact ⟨by omega, fun eq => by omega⟩

theorem Room.fresh {q : Modules.Path} (h : Room sc stack [[.name q 0]] xs)
    (body : Body sc k xs) : k ∉ stack := by
  intro mem
  obtain ⟨_, _, _, bad⟩ := (h k mem xs body).2 rfl _ List.mem_cons_self
  cases bad

theorem Room.enter {w : TyW} (h : Room sc stack [w] (xs ++ ys))
    (body : Body sc ⟨r, b⟩ (xs ++ ys)) (loc : scopeOf sc r b = some src) :
    Room src (⟨r, b⟩ :: stack) (b.entries.map entryItem) ys := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  intro k mem zs visit
  have le : nodes (xs ++ ys) ≤ nodes zs := by
    rcases List.mem_cons.mp mem with eq | old
    · subst k
      exact Nat.le_of_eq (congrArg nodes (body.unique visit))
    · exact (h k old zs visit).1
  rw [nodes_append] at le
  refine ⟨by omega, ?_⟩
  intro _ t ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  exact ⟨_, _, _, rfl⟩

/-! ## The newest record for each key -/

structure Good (sc : NameScope) (stack : List BindingKey) (m : BindingMemo) : Prop where
  busy : ∀ k, m.lookup k = some none ↔ k ∈ stack
  known : ∀ k as, m.lookup k = some (some as) → ∀ xs, Body sc k xs → Done as xs

theorem Good.empty (sc : NameScope) : Good sc [] [] := by
  constructor
  · intro k; simp
  · intro k as h; cases h

theorem Good.enter (h : Good sc stack m) (loc : scopeOf sc r b = some src) :
    Good src (⟨r, b⟩ :: stack) ((⟨r, b⟩, none) :: m) := by
  obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  constructor
  · intro j
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      simp [List.lookup_cons, miss, eq, h.busy]
  · intro j as hit zs visit
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp at hit
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      rw [List.lookup_cons, miss] at hit
      exact h.known _ _ hit _ visit

theorem Good.leave (h : Good src (⟨r, b⟩ :: stack) m) (loc : scopeOf sc r b = some src)
    (fresh : BindingKey.mk r b ∉ stack) (body : Body sc ⟨r, b⟩ xs) (done : Done as xs) :
    Good sc stack ((⟨r, b⟩, some as) :: m) := by
  obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  constructor
  · intro j
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp [fresh]
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      simp [List.lookup_cons, miss, eq, h.busy]
  · intro j bs hit zs visit
    by_cases eq : j = BindingKey.mk r b
    · subst j
      simp at hit
      subst bs
      rw [← body.unique visit]
      exact done
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      rw [List.lookup_cons, miss] at hit
      exact h.known _ _ hit _ visit

end Kernel.L3.ExpansionMemo
