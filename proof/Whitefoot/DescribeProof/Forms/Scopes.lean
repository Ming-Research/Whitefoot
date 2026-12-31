module

public import Whitefoot.DescribeProof.Forms.Params

/-!
# The names in scope at a point (part L8, #2025)

Each root in scope at a point of a function is a parameter or a name with a
position, so none stands for a reference's referent and none is the slot of a
displaced value (`pointScope_own`). The bindings that leave scope on an edge
are among them (`leaving_own`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

/-- Each name of a list is one of its own (`OwnName`). -/
def NamesOwn (names : List String) : Prop := ∀ x ∈ names, OwnName x

/-- So is each binding a scope gives. -/
def ScopeOwn (scope : List (String × String)) : Prop := ∀ e ∈ scope, OwnName e.2

theorem names_append {a b : List String} (ha : NamesOwn a) (hb : NamesOwn b) : NamesOwn (a ++ b) :=
  fun x mem => (List.mem_append.1 mem).elim (ha x) (hb x)

theorem scope_append {a b : List (String × String)} (ha : ScopeOwn a) (hb : ScopeOwn b) : ScopeOwn (a ++ b) :=
  fun x mem => (List.mem_append.1 mem).elim (ha x) (hb x)

theorem scope_names {a : List (String × String)} (h : ScopeOwn a) : NamesOwn (a.map (·.2)) := by
  intro x mem
  obtain ⟨e, there, rfl⟩ := List.mem_map.1 mem
  exact h e there

theorem binders_own (l : List String) (pos : SPos) : NamesOwn (l.map (binderName · pos)) := by
  intro x mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 mem
  exact own_binder y pos

theorem bound_own (s : Tree) (k : Nat) (blk : SPos) : ScopeOwn (boundIn s k blk) := by
  intro e mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 mem
  exact own_binder y blk

theorem lets_own : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    ScopeOwn env → ScopeOwn (letsBefore ss b j i env)
  | [], _, _, _, _, h => by
    simp only [letsBefore]
    exact h
  | s :: rest, b, j, i, env, h => by
    simp only [letsBefore]
    split
    · refine lets_own rest b (j + 1) i _ (scope_append ?_ h)
      intro e mem
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 mem
      exact own_binder y _
    · exact h

theorem scopeIn_own {keeps : Tree → SPos → List (String × String)} (hk : ∀ s q, ScopeOwn (keeps s q)) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
      ScopeOwn env → ScopeOwn (scopeIn keeps ss b pos env)
  | [], _, _, _, h => by
    simp only [scopeIn]
    exact h
  | [i], ss, b, env, h => by
    simp only [scopeIn]
    exact lets_own ss b 0 i env h
  | i :: k :: rest, ss, b, env, h => by
    have before := lets_own ss b 0 i env h
    simp only [scopeIn]
    split
    · split
      · exact scopeIn_own hk rest _ _ _ (scope_append (bound_own _ k _) (scope_append (hk _ _) before))
      · exact scope_append (bound_own _ k _) (scope_append (hk _ _) before)
    · exact before

theorem captures_own (pos : SPos) : NamesOwn (countedCaptures pos) := by
  intro x mem
  rcases List.mem_cons.1 mem with rfl | mem
  · exact own_binder _ pos
  · obtain rfl := List.mem_singleton.1 mem
    exact own_binder _ pos

section Function

variable {f : SourceFn}

theorem params_scope (own : NamesOwn f.params) : ScopeOwn (f.params.reverse.map fun p => (p, p)) := by
  intro e mem
  obtain ⟨p, there, rfl⟩ := List.mem_map.1 mem
  exact own p (List.mem_reverse.1 there)

theorem scopeAt_own (own : NamesOwn f.params) (pos : SPos) : ScopeOwn (scopeAt f pos) :=
  scopeIn_own (fun _ _ _ mem => absurd mem List.not_mem_nil) pos f.body [] _ (params_scope own)

theorem rootsBefore_own (own : NamesOwn f.params) (pos : SPos) : NamesOwn (rootsBefore f pos) := by
  unfold rootsBefore
  refine scope_names (scopeIn_own (fun s q e mem => ?_) pos f.body [] _ (params_scope own))
  split at mem
  · obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
    exact captures_own q x there
  · exact absurd mem List.not_mem_nil

theorem scopeOfPoint_own (own : NamesOwn f.params) (pos : SPos) (phase : Nat) :
    NamesOwn (scopeOfPoint f pos phase) := by
  unfold scopeOfPoint
  dsimp only
  refine names_append ?_ (rootsBefore_own own pos)
  split
  · split
    · exact names_append (scope_names (bound_own _ 0 _)) (captures_own pos)
    · split
      · exact scope_names (bound_own _ 0 _)
      · exact binders_own _ pos
  · exact fun x mem => absurd mem List.not_mem_nil

theorem siteScope_own (own : NamesOwn f.params) (pos : SPos) (x : String) : NamesOwn (siteScope f pos x) := by
  unfold siteScope
  dsimp only
  split
  · exact fun x mem => absurd mem List.not_mem_nil
  · split
    · exact rootsBefore_own own _
    · exact scopeOfPoint_own own _ _

theorem posInfo_own (own : NamesOwn f.params) {pos : SPos} {pi : PosInfo} (h : posInfo f pos = some pi) :
    NamesOwn pi.here ∧ NamesOwn pi.header ∧ NamesOwn pi.site := by
  unfold posInfo at h
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨scopeOfPoint_own own _ _, scopeOfPoint_own own _ _, ?_⟩
  dsimp only
  split
  · exact siteScope_own own _ _
  · exact fun x mem => absurd mem List.not_mem_nil

theorem pointScope_own (own : NamesOwn f.params) (pos : SPos) (phase : Nat) :
    NamesOwn (pointScopeBy posInfo f pos phase) := by
  unfold pointScopeBy
  dsimp only
  repeat' split
  all_goals first
    | exact names_append (scope_names (bound_own _ _ _))
        fun x mem => (posInfo_own own (by assumption)).1 x (List.mem_of_mem_drop mem)
    | exact (posInfo_own own (by assumption)).1
    | exact (posInfo_own own (by assumption)).2.1
    | exact (posInfo_own own (by assumption)).2.2
    | exact scopeOfPoint_own own _ _

/-- The bindings that leave scope on an edge that establishes none. -/
theorem leaving_own (own : NamesOwn f.params) (fromPos : SPos) (fromPhase : Nat) (toPos : SPos) (toPhase : Nat) :
    NamesOwn (leavingRootsBy posInfo f fromPos fromPhase toPos toPhase []) := by
  intro b mem
  have here := pointScope_own own fromPos fromPhase
  unfold leavingRootsBy at mem
  dsimp only at mem
  have mem := (List.mem_filter.1 mem).1
  split at mem
  · exact absurd mem List.not_mem_nil
  · rw [List.nil_append] at mem
    repeat' split at mem
    all_goals first
      | exact here b mem
      | exact here b (List.mem_of_mem_drop mem)
      | (rcases List.mem_append.1 mem with mem | mem
         · exact here b ((List.takeWhile_sublist _).subset mem)
         · rcases List.mem_cons.1 mem with rfl | mem
           · exact own_binder _ _
           · exact here b (List.mem_of_mem_drop mem))

end Function

end FormsProof

end Kernel
