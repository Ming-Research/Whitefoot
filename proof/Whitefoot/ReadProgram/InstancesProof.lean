module

public import Whitefoot.ReadProgram.Instances
public import Whitefoot.TypeProof.Instances

/-!
# What the instances of a program cover (FN-6, MOD-8)

A walk that ends holds every root and is closed under calls. So every function
of the bound unit with a body has an instance in it or is a generic one that
none is of, and the callee of each call in an instance's body is an instance
of the list.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Params Program Inst closureLoop succsOf)

section
variable {pr : Params} {p : Program}

/-- The walk keeps what it holds. -/
theorem loop_keeps : ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)),
    ∀ x ∈ vs, x ∈ (closureLoop pr p fuel qs vs).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro qs vs x hx
    cases qs with
    | nil => simpa [closureLoop] using hx
    | cons q qs => simpa [closureLoop] using hx
  | succ n ih =>
    intro qs vs x hx
    cases qs with
    | nil => simpa [closureLoop] using hx
    | cons q qs =>
      rw [closureLoop]
      split
      · exact ih _ _ x hx
      · exact ih _ _ x (List.mem_append_left _ hx)

/-- What holds of the roots and passes to each callee holds of every
instance of the walk, ended or not. -/
theorem loop_all {P : Inst → Prop} (step : ∀ i, P i → ∀ j ∈ succsOf pr p i, P j) :
    ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)), (∀ x ∈ vs, P x.1) →
      ∀ x ∈ (closureLoop pr p fuel qs vs).1, P x.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro qs vs all
    cases qs with
    | nil => simpa [closureLoop] using all
    | cons q qs => simpa [closureLoop] using all
  | succ n ih =>
    intro qs vs all
    cases qs with
    | nil => simpa [closureLoop] using all
    | cons q qs =>
      rw [closureLoop]
      split
      · exact ih _ _ all
      · rename_i now found
        refine ih _ _ fun x hx => ?_
        rcases List.mem_append.1 hx with old | fresh
        · exact all x old
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 fresh
          exact step now.1 (all now (List.mem_of_getElem? found)) j (List.mem_filter.1 hj).1

/-- A walk that ends holds the callees of each instance it holds. -/
theorem loop_closed : ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)),
    (∀ k iv, vs[k]? = some iv → k ∈ qs ∨ ∀ j ∈ succsOf pr p iv.1, j ∈ vs.map (·.1)) →
    (closureLoop pr p fuel qs vs).2 = true →
    ∀ iv ∈ (closureLoop pr p fuel qs vs).1, ∀ j ∈ succsOf pr p iv.1, j ∈ (closureLoop pr p fuel qs vs).1.map (·.1) := by
  intro fuel
  have done : ∀ vs : List (Inst × Option Nat),
      (∀ k iv, vs[k]? = some iv → k ∈ ([] : List Nat) ∨ ∀ j ∈ succsOf pr p iv.1, j ∈ vs.map (·.1)) →
      ∀ iv ∈ vs, ∀ j ∈ succsOf pr p iv.1, j ∈ vs.map (·.1) := by
    intro vs inv iv mem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 mem
    exact (inv k iv hk).resolve_left (by simp)
  induction fuel with
  | zero =>
    intro qs vs inv ends
    cases qs with
    | nil =>
      rw [closureLoop]
      exact done vs inv
    | cons q qs => simp [closureLoop] at ends
  | succ n ih =>
    intro qs vs inv ends
    cases qs with
    | nil =>
      rw [closureLoop]
      exact done vs inv
    | cons q qs =>
      rw [closureLoop] at ends ⊢
      cases at_ : vs[q]? with
      | none =>
        simp only [at_] at ends ⊢
        refine ih qs vs (fun k iv hk => ?_) ends
        rcases inv k iv hk with mem | closed
        · rcases List.mem_cons.1 mem with e | mem
          · rw [e, at_] at hk
            cases hk
          · exact .inl mem
        · exact .inr closed
      | some now =>
        simp only [at_] at ends ⊢
        refine ih _ _ (fun k iv hk => ?_) ends
        by_cases old : k < vs.length
        · rw [List.getElem?_append_left old] at hk
          have further : ∀ j ∈ succsOf pr p iv.1, j ∈ vs.map (·.1) →
              j ∈ (vs ++ ((succsOf pr p now.1).filter fun j => !(vs.any fun x => x.1 == j)).map
                fun j => (j, some q)).map (·.1) := fun j _ h => by
            rw [List.map_append]
            exact List.mem_append_left _ h
          rcases inv k iv hk with mem | closed
          · rcases List.mem_cons.1 mem with e | mem
            · refine .inr fun j hj => ?_
              rw [e, at_] at hk
              cases hk
              rw [List.map_append]
              by_cases there : (vs.any fun x => x.1 == j) = true
              · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 there
                exact List.mem_append_left _ (List.mem_map.2 ⟨x, hx, eq_of_beq e⟩)
              · refine List.mem_append_right _ (List.mem_map.2 ⟨(j, some q), List.mem_map.2 ⟨j, ?_, rfl⟩, rfl⟩)
                exact List.mem_filter.2 ⟨hj, by rw [Bool.not_eq_true] at there; rw [there]; rfl⟩
            · exact .inl (List.mem_append_left _ mem)
          · exact .inr fun j hj => further j hj (closed j hj)
        · refine .inl (List.mem_append_right _ (List.mem_map.2 ⟨k - vs.length, List.mem_range.2 ?_, by omega⟩))
          have bound := (List.getElem?_eq_some_iff.1 hk).1
          rw [List.length_append, List.length_map] at bound
          omega

/-- The walk holds each instance once. -/
theorem loop_nodup : ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)),
    (vs.map (·.1)).Nodup → ((closureLoop pr p fuel qs vs).1.map (·.1)).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro qs vs one
    cases qs with
    | nil => simpa [closureLoop] using one
    | cons q qs => simpa [closureLoop] using one
  | succ n ih =>
    intro qs vs one
    cases qs with
    | nil => simpa [closureLoop] using one
    | cons q qs =>
      rw [closureLoop]
      split
      · exact ih _ _ one
      · rename_i now _
        refine ih _ _ ?_
        rw [List.map_append, List.map_map]
        have same : ((fun x : Inst × Option Nat => x.1) ∘ fun j => (j, some q)) = id := rfl
        rw [same, List.map_id, List.nodup_append]
        refine ⟨one, List.Pairwise.filter _ (L3.dedup_nodup _), ?_⟩
        intro a ha b hb e
        subst e
        have fresh := (List.mem_filter.1 hb).2
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        have there : (vs.any fun y => y.1 == x.1) = true := List.any_eq_true.2 ⟨x, hx, by simp⟩
        rw [there] at fresh
        cases fresh

end

/-- Every root is one of the instances. -/
theorem root_mem {g : Given} {p : Program} {i : Inst} (h : i ∈ roots g p) : i ∈ instancesOf g p :=
  List.mem_map.2 ⟨(i, none), loop_keeps _ _ _ _ (List.mem_map.2 ⟨i, h, rfl⟩), rfl⟩

theorem instances_all {g : Given} {p : Program} {P : Inst → Prop} (start : ∀ i ∈ roots g p, P i)
    (step : ∀ i, P i → ∀ j ∈ succsOf g.modules p i, P j) : ∀ i ∈ instancesOf g p, P i := by
  intro i h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  refine loop_all step g.fuel _ _ (fun y hy => ?_) x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  exact start j hj

/-- Where the walk ends, a call in the body of an instance selects an instance
of the list. -/
theorem instances_closed {g : Given} {p : Program} (ends : (walk g p).2 = true) {i j : Inst}
    (h : i ∈ instancesOf g p) (calls : j ∈ succsOf g.modules p i) : j ∈ instancesOf g p := by
  obtain ⟨iv, mem, rfl⟩ := List.mem_map.1 h
  refine loop_closed g.fuel _ _ (fun k iv hk => .inl ?_) ends iv mem j calls
  have bound := (List.getElem?_eq_some_iff.1 hk).1
  rw [List.length_map] at bound
  exact List.mem_range.2 bound

/-- The callee `calledInstance` gives for a site is one of the instances. -/
theorem called_mem {g : Given} {p : Program} (ends : (walk g p).2 = true) {i j : Inst} {s : Modules.Site}
    (h : i ∈ instancesOf g p) (called : ReadRecords.calledInstance g.modules p i s = some j) :
    j ∈ instancesOf g p := by
  refine instances_closed ends h ?_
  unfold ReadRecords.calledInstance at called
  obtain ⟨step, mem, gives⟩ := List.exists_of_findSome?_eq_some called
  refine (L3.mem_dedup _ _).2 (List.mem_filterMap.2 ⟨step, mem, ?_⟩)
  cases step with
  | inst a t =>
    simp only [Option.ite_none_right_eq_some] at gives
    exact gives.2
  | op => cases gives

theorem instances_nodup {g : Given} {p : Program} : (instancesOf g p).Nodup := by
  refine loop_nodup _ _ _ ?_
  rw [List.map_map, show ((fun x : Inst × Option Nat => x.1) ∘ fun i => (i, none)) = id from rfl, List.map_id]
  exact L3.dedup_nodup _

/-- Every function of the bound unit with a body has an instance here, or is a
generic one listed as having none. -/
theorem functions_covered {g : Given} {p : Program} {r : Modules.DeclRef} {f : Modules.FileId}
    {d : Modules.DeclView} (h : (r, f, d) ∈ unitFunctions p) :
    (∃ i ∈ instancesOf g p, i.fn = r) ∨ (d.generic = true ∧ r ∈ withoutInstance p (instancesOf g p)) := by
  cases generic : d.generic with
  | false =>
    refine .inl ⟨⟨r, [], []⟩, root_mem ((L3.mem_dedup _ _).2 (List.mem_map.2 ⟨r, ?_, rfl⟩)), rfl⟩
    exact List.mem_append_right _ (List.mem_map.2 ⟨(r, f, d), List.mem_filter.2 ⟨h, by simp [generic]⟩, rfl⟩)
  | true =>
    cases have_ : (instancesOf g p).any (·.fn == r) with
    | true =>
      obtain ⟨i, mem, e⟩ := List.any_eq_true.1 have_
      exact .inl ⟨i, mem, eq_of_beq e⟩
    | false =>
      exact .inr ⟨rfl, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, h, rfl⟩, by simp [have_]⟩⟩

end Kernel.ReadProgram
