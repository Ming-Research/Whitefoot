import Whitefoot.ConcurrencyProof.MemberEdits
import Whitefoot.ConcurrencyProof.ReplayRows

/-! # A row that runs in isolation runs in the actual store (#1124)

`rowRuns` takes a row that runs to its control from the isolated store and
gives its run from the actual one, with the same events and the same control,
where the two stores agree at each place the row accesses
(`StorePut.Agrees`). Every access of the row is then defined in both, reads
the same value and writes the same one; the write succeeds because the stores
also agree on whether the place is a map's entry. The two stores receive the
same edits (`MemberEdits.Edited`), so what they agreed on, they still agree
on. The proof about rows (`MemberRows.lean`) starts from this.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's store for part L12's comparison.
-/

namespace Kernel
namespace MemberRowRun

open StorePut (Agrees)
open MemberEdits (Edited)
open ReplayRows (mem_of_run)
open ChildWrites (accesses_single)

variable {P : Type}

/-- An access is defined alike in two stores that agree at its place. -/
theorem definedSame {a b : Store} {x : Access} {hs : List ObjId} (h : PlaceAgrees a b x.place) :
    x.defined a hs = x.defined b hs := by
  unfold Access.defined Store.holds
  rw [h.1, h.2 x.place (ov_covers_refl _)]

/-- The row's run from `b` gives its run from `a`. -/
theorem rowRuns {r : StrandReach} (row : Row P) :
    ∀ {a b b' : Store} {acc evs : List RowEvent} {ctl : Control P},
      execRow r row b acc = .ok b' evs ctl →
      (∀ x ∈ RowEvent.accesses evs, Agrees a b x.place) →
      ∃ a', execRow r row a acc = .ok a' evs ctl ∧ Edited a b a' b' := by
  induction row with
  | outside why =>
    intro a b b' acc evs ctl run
    simp [execRow] at run
  | finish c =>
    intro a b b' acc evs ctl run _
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨a, rfl, .refl _ _⟩
  | read p k ih =>
    intro a b b' acc evs ctl run same
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i v d get
    have here := same _ (mem_of_run run (by rw [accesses_single]; exact List.mem_singleton_self _))
    have d' := (definedSame (hs := r.holding) here.1).trans d
    have get' := (readEq here.1).trans get
    obtain ⟨a', ok, edited⟩ := ih v run same
    refine ⟨a', ?_, edited⟩
    simp only [execRow, d', get']
    exact ok
  | consume p k mark ih =>
    intro a b b' acc evs ctl run same
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i v b₀ d get put
    have here := same _ (mem_of_run run (by rw [accesses_single]; exact List.mem_singleton_self _))
    have d' := (definedSame (hs := r.writeHolding) here.1).trans d
    have get' := (readEq here.1).trans get
    obtain ⟨a₀, put'⟩ := here.putDefined (Access.defined_exists d) put
    have first := Edited.put put' put (Access.defined_exists d') (Access.defined_exists d)
    obtain ⟨a', ok, edited⟩ := ih v run (fun x hx => first.entry _ (same x hx))
    refine ⟨a', ?_, first.trans edited⟩
    simp only [execRow, d', get', put']
    exact ok
  | write p h next ih =>
    intro a b b' acc evs ctl run same
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i b₀ d put
    have here := same _ (mem_of_run run (by rw [ObjectPlaces.accesses_ofWrite]; exact List.mem_singleton_self _))
    have d' := (definedSame (hs := r.writeHolding) here.1).trans d
    obtain ⟨a₀, put'⟩ := here.putDefined (Access.defined_exists d) put
    have first := Edited.put put' put (Access.defined_exists d') (Access.defined_exists d)
    obtain ⟨a', ok, edited⟩ := ih run (fun x hx => first.entry _ (same x hx))
    refine ⟨a', ?_, first.trans edited⟩
    simp only [execRow, d', put']
    exact ok
  | claim p update k ih =>
    intro a b b' acc evs ctl run same
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i v d get
    split at run
    · rename_i none'
      have here := same _ (mem_of_run run (by rw [accesses_single]; exact List.mem_singleton_self _))
      have d' := (definedSame (hs := r.writeHolding) here.1).trans d
      have get' := (readEq here.1).trans get
      obtain ⟨a', ok, edited⟩ := ih v run same
      refine ⟨a', ?_, edited⟩
      simp only [execRow, d', get', none']
      exact ok
    · rename_i new some'
      split at run <;> try contradiction
      rename_i b₀ put
      have here := same _ (mem_of_run run (by rw [accesses_single]; exact List.mem_singleton_self _))
      have d' := (definedSame (hs := r.writeHolding) here.1).trans d
      have get' := (readEq here.1).trans get
      obtain ⟨a₀, put'⟩ := here.putDefined (Access.defined_exists d) put
      have first := Edited.put put' put (Access.defined_exists d') (Access.defined_exists d)
      obtain ⟨a', ok, edited⟩ := ih v run (fun x hx => first.entry _ (same x hx))
      refine ⟨a', ?_, first.trans edited⟩
      simp only [execRow, d', get', some', put']
      exact ok

end MemberRowRun
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.MemberRowRun.readSame : type_of% @Kernel.readEq := @Kernel.readEq
