module

public import Whitefoot.ArgumentOffsets
public import Whitefoot.DescribeProof.Expressions.AtomShapes

/-! # The ordered atoms of a subscript in the source and its record -/

@[expose] public section

namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open DescribeProof.RootTypes (ref_one)
open Modules (AtomW PStep)

/-- The projection used by offsetsOf, applied to one step. -/
def borrowStep (s : Tree) : List Tree :=
  match s.kids with
  | _ :: .node "atom" ks :: rest =>
    .node "atom" ks :: (match rest with
      | .node "range_tail" [_, hi] :: _ => [hi]
      | _ => [])
  | _ => []

/-- GRAM-5 puts the lower bound first. The upper bound is the only
atom of the optional tail. A field or dereference has neither. -/
theorem step_order {s : Tree} (good : Good s) (kind : s.prod = "psuffix") :
    borrowStep s = stepAtoms s ∧
    stepAtoms s = (child? s "atom").toList ++
      ((child? s "range_tail").bind (fun t => child? t "atom")).toList ∧
    (child? s "atom" = none → child? s "range_tail" = none) := by
  obtain ⟨p, hp, shape⟩ := good.derived
  rw [kind] at hp
  have rhs : p.rhs = .alt [.seq [.k ".", .term .ident], .seq [.k ".", .term .typeid, .k ".", .term .ident],
      .seq [.k "[", .r "atom", .opt (.r "range_tail"), .k "]"], .k "^"] :=
    rhs_of (n := "psuffix") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨x, mem, shape⟩ := inv_alt shape
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold borrowStep stepAtoms child?
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨_, _, eq, a, rest⟩ := inv_seqCons shape
    obtain ⟨_, _, rfl, b, last⟩ := inv_seqCons rest
    cases inv_seqNil last
    obtain ⟨_, rfl, _⟩ := inv_term (t := .fixed ".") a
    obtain ⟨_, rfl, _⟩ := inv_term b
    rw [eq]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · obtain ⟨_, _, eq, a, rest⟩ := inv_seqCons shape
    obtain ⟨_, _, rfl, b, rest⟩ := inv_seqCons rest
    obtain ⟨_, _, rfl, c, rest⟩ := inv_seqCons rest
    obtain ⟨_, _, rfl, d, last⟩ := inv_seqCons rest
    cases inv_seqNil last
    obtain ⟨_, rfl, _⟩ := inv_term (t := .fixed ".") a
    obtain ⟨_, rfl, _⟩ := inv_term b
    obtain ⟨_, rfl, _⟩ := inv_term (t := .fixed ".") c
    obtain ⟨_, rfl, _⟩ := inv_term d
    rw [eq]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · obtain ⟨_, _, eq, a, rest⟩ := inv_seqCons shape
    obtain ⟨_, _, rfl, b, rest⟩ := inv_seqCons rest
    obtain ⟨_, _, rfl, c, rest⟩ := inv_seqCons rest
    obtain ⟨_, _, rfl, d, last⟩ := inv_seqCons rest
    cases inv_seqNil last
    obtain ⟨_, rfl, _⟩ := inv_term (t := .fixed "[") a
    obtain ⟨lo, rfl⟩ := ref_one b
    obtain ⟨_, rfl, _⟩ := inv_term (t := .fixed "]") d
    rcases inv_opt c with rfl | tail
    · rw [eq]
      exact ⟨rfl, rfl, by intro h; cases h⟩
    obtain ⟨ks, rfl⟩ := ref_one tail
    have found : child? s "range_tail" = some (.node "range_tail" ks) := by
      unfold child?
      rw [eq]
      rfl
    obtain ⟨_, _, rfl⟩ := DescribeProof.tail_kids (l := ks) (good.child found).good.derived
    rw [eq]
    exact ⟨rfl, rfl, by intro h; cases h⟩
  · obtain ⟨_, eq, _⟩ := inv_term (t := .fixed "^") shape
    rw [eq]
    exact ⟨rfl, rfl, fun _ => rfl⟩

def recordedAtoms : PStep → List AtomW
  | .index a => [a]
  | .range lo hi => [lo, hi]
  | _ => []

/-- Use the exact recursive reads of stepAt. Neither equal values nor
repeated spans collapse an endpoint. -/
theorem step_atoms_at {s : Tree} {w : Where} {fuel : Nat} {step : PStep}
    (good : Good s) (kind : s.prod = "psuffix")
    (read : (stepAt (fuel + 1) w s).1 = some step) :
    (stepAtoms s).mapM (fun a => (atomAt fuel w a).1) = some (recordedAtoms step) := by
  obtain ⟨_, order, absent⟩ := step_order good kind
  rw [order]
  rw [stepAt] at read
  cases lo : child? s "atom" with
  | none =>
    rw [lo] at read
    rw [absent lo]
    dsimp only at read
    split at read <;> try split at read
    all_goals cases read <;> rfl
  | some a =>
    rw [lo] at read
    dsimp only at read
    cases left : (atomAt fuel w a).1 with
    | none => rw [left] at read; cases read
    | some x =>
      rw [left] at read
      cases tail : child? s "range_tail" with
      | none =>
        rw [tail] at read
        cases read
        simp [left, recordedAtoms]
      | some t =>
        rw [tail] at read
        dsimp only at read
        cases hi : child? t "atom" with
        | none => rw [hi] at read; cases read
        | some b =>
          rw [hi] at read
          obtain ⟨y, right, eq⟩ := Option.map_eq_some_iff.mp read
          cases eq
          simp [hi, left, right, recordedAtoms]

end Kernel.ReadRecords
