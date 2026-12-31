module

public import Whitefoot.StateProof.ReadMap.Norm

/-!
# The names the reads of a clause read through

A read that a clause forms is in formation's form, with each entry former at
its root. It reads through no name the clause as written does not
(`rel_through`), and holds no other name (`reads_occ`).
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst ReadMapProof

variable {x : String}

mutual
theorem formed_through {u : Term} (hu : Through x u) : ∀ t : Term, u ∈ t.formedReads → Through x t
  | .lit .., h => by simp [Term.formedReads] at h
  | .flt .., h => by simp [Term.formedReads] at h
  | .name _, h => by
    simp only [Term.formedReads, List.mem_singleton] at h
    rw [← h]
    exact hu
  | .entry _, h => by
    simp only [Term.formedReads, List.mem_singleton] at h
    rw [← h]
    exact hu
  | .field t _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_through hu t h
    · rw [← h]
      exact hu
  | .payload t _ _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_through hu t h
    · rw [← h]
      exact hu
  | .deref t, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact .inr (formed_through hu t h)
    · rw [← h]
      exact hu
  | .index t i, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact .inl (formed_through hu t h)
    · exact .inr (formed_through hu i h)
    · rw [← h]
      exact hu
  | .measure t _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_through hu t h
    · rw [← h]
      exact hu
  | .row _ _ args, h => formeds_through hu args (by simpa only [Term.formedReads] using h)
  | .add a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    exact h.imp (formed_through hu a) (formed_through hu b)
  | .sub a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    exact h.imp (formed_through hu a) (formed_through hu b)
  | .mul a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    exact h.imp (formed_through hu a) (formed_through hu b)

theorem formeds_through {u : Term} (hu : Through x u) :
    ∀ ts : Terms, u ∈ Terms.formedReads ts → ThroughTs x ts
  | .nil, h => by simp [Terms.formedReads] at h
  | .cons t r, h => by
    simp only [Terms.formedReads, List.mem_append] at h
    exact h.imp (formed_through hu t) (formeds_through hu r)
end

mutual
theorem norm_through : ∀ (e : Bool) (t : Term), Through x (t.normAt e) → Through x t
  | _, .lit .., h => by simp [Term.normAt, Through] at h
  | _, .flt .., h => by simp [Term.normAt, Through] at h
  | e, .name _, h => by cases e <;> simp [Term.normAt, Through] at h
  | _, .entry t, h => norm_through true t (by simpa only [Term.normAt] using h)
  | e, .field t _, h => norm_through e t (by simpa only [Term.normAt, Through] using h)
  | e, .payload t _ _, h => norm_through e t (by simpa only [Term.normAt, Through] using h)
  | e, .deref t, h => by
    simp only [Term.normAt, Through, bareName_norm] at h
    exact h.imp id (norm_through e t)
  | e, .index t i, h => by
    simp only [Term.normAt, Through] at h
    exact h.imp (norm_through e t) (norm_through false i)
  | e, .measure t _, h => norm_through e t (by simpa only [Term.normAt, Through] using h)
  | _, .row _ _ args, h => norms_through args (by simpa only [Term.normAt, Through] using h)
  | e, .add a b, h => by
    simp only [Term.normAt, Through] at h
    exact h.imp (norm_through e a) (norm_through e b)
  | e, .sub a b, h => by
    simp only [Term.normAt, Through] at h
    exact h.imp (norm_through e a) (norm_through e b)
  | e, .mul a b, h => by
    simp only [Term.normAt, Through] at h
    exact h.imp (norm_through e a) (norm_through e b)

theorem norms_through : ∀ ts : Terms, ThroughTs x (Terms.normAt ts) → ThroughTs x ts
  | .nil, h => by simp [Terms.normAt, ThroughTs] at h
  | .cons t r, h => by
    simp only [Terms.normAt, ThroughTs] at h
    exact h.imp (norm_through false t) (norms_through r)
end

theorem term_through {u t : Term} (hu : Through x u) (h : u ∈ t.reads) : Through x t :=
  norm_through false t (formed_through hu _ h)

theorem ends_through {u : Term} {b : Binder} (hu : Through x u) (h : u ∈ b.lo.reads ++ b.hi.reads) :
    Through x b.lo ∨ Through x b.hi :=
  (List.mem_append.1 h).imp (term_through hu) (term_through hu)

theorem rel_through {u : Term} (hu : Through x u) : ∀ r : Rel, u ∈ r.reads → RelThrough x r
  | .truth1 _ a, h => rel_through hu a h
  | .truth2 _ a b, h => (List.mem_append.1 h).imp (rel_through hu a) (rel_through hu b)
  | .cmp _ _ _, h | .defined _ _ _, h | .paired _ _, h =>
    (List.mem_append.1 h).imp (term_through hu) (term_through hu)
  | .isV _ _ _, h | .bare _, h => term_through hu h
  | .unchanged t, h =>
    (List.mem_append.1 h).elim (term_through hu) (term_through (t := .entry t) hu)

/-! ## The names a read holds -/

mutual
theorem formed_occ {u : Term} (hu : x ∈ Frames.occ u) : ∀ t : Term, u ∈ t.formedReads → x ∈ Frames.occ t
  | .lit .., h => by simp [Term.formedReads] at h
  | .flt .., h => by simp [Term.formedReads] at h
  | .name _, h => by
    simp only [Term.formedReads, List.mem_singleton] at h
    rw [← h]
    exact hu
  | .entry _, h => by
    simp only [Term.formedReads, List.mem_singleton] at h
    rw [← h]
    exact hu
  | .field t _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_occ hu t h
    · rw [← h]
      exact hu
  | .payload t _ _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_occ hu t h
    · rw [← h]
      exact hu
  | .deref t, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_occ hu t h
    · rw [← h]
      exact hu
  | .index t i, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · simp only [Frames.occ, List.mem_append]
      exact .inl (formed_occ hu t h)
    · simp only [Frames.occ, List.mem_append]
      exact .inr (formed_occ hu i h)
    · rw [← h]
      exact hu
  | .measure t _, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_occ hu t h
    · rw [← h]
      exact hu
  | .row _ _ args, h => formeds_occ hu args (by simpa only [Term.formedReads] using h)
  | .add a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    simp only [Frames.occ, List.mem_append]
    exact h.imp (formed_occ hu a) (formed_occ hu b)
  | .sub a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    simp only [Frames.occ, List.mem_append]
    exact h.imp (formed_occ hu a) (formed_occ hu b)
  | .mul a b, h => by
    simp only [Term.formedReads, List.mem_append] at h
    simp only [Frames.occ, List.mem_append]
    exact h.imp (formed_occ hu a) (formed_occ hu b)

theorem formeds_occ {u : Term} (hu : x ∈ Frames.occ u) :
    ∀ ts : Terms, u ∈ Terms.formedReads ts → x ∈ Frames.occs ts
  | .nil, h => by simp [Terms.formedReads] at h
  | .cons t r, h => by
    simp only [Terms.formedReads, List.mem_append] at h
    simp only [Frames.occs, List.mem_append]
    exact h.imp (formed_occ hu t) (formeds_occ hu r)
end

theorem term_occ {u t : Term} (hu : x ∈ Frames.occ u) (h : u ∈ t.reads) : x ∈ Frames.occ t := by
  have mem := formed_occ hu _ h
  unfold Term.norm at mem
  rwa [occ_norm] at mem

/-- A read a relation forms holds no other name than the relation does. -/
theorem reads_occ {u : Term} (hu : x ∈ Frames.occ u) : ∀ r : Rel, u ∈ r.reads → x ∈ relNames r
  | .truth1 _ a, h => reads_occ hu a h
  | .truth2 _ a b, h =>
    List.mem_append.2 ((List.mem_append.1 h).imp (reads_occ hu a) (reads_occ hu b))
  | .cmp _ _ _, h | .defined _ _ _, h | .paired _ _, h =>
    List.mem_append.2 ((List.mem_append.1 h).imp (term_occ hu) (term_occ hu))
  | .isV _ _ _, h | .bare _, h => term_occ hu h
  | .unchanged t, h =>
    (List.mem_append.1 h).elim (term_occ hu) (term_occ (t := .entry t) hu)

end ClauseRoots
end Kernel
