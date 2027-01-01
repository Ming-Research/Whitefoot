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

/-- The base of a place has no direct offset atom. Even an entry
former has only suffix children, and the body reader reports it. -/
private theorem base_empty {ks : List Tree} (good : Good (.node "pbase" ks)) :
    stepAtoms (.node "pbase" ks) = [] := by
  obtain ⟨p, hp, shape⟩ := good.derived
  have rhs : p.rhs = .alt [.term .ident, .seq [.k "entry", .k "(", .term .ident, .star (.r "psuffix"), .k ")"]] :=
    rhs_of (n := "pbase") (by decide +kernel) hp
  rw [rhs] at shape
  apply List.flatMap_eq_nil_iff.mpr
  intro k hk
  rcases kid_of shape k hk with ⟨_, _, rfl, _⟩ | ⟨q, _, rfl, mem, _⟩
  · rfl
  · have only : q ∈ ["psuffix"] := mem
    rw [List.mem_singleton.mp only]
    rfl

theorem place_order {p : Tree} (good : Good p) (kind : p.prod = "place") :
    p.kids.drop 1 = children p "psuffix" ∧
    (p.kids.drop 1).flatMap borrowStep = p.kids.flatMap stepAtoms ∧
    p.kids.flatMap stepAtoms = (children p "psuffix").flatMap stepAtoms := by
  obtain ⟨pr, hp, shape⟩ := good.derived
  rw [kind] at hp
  have all := DescribeProof.RootTypes.place_steps hp shape
  have rhs : pr.rhs = .seq [.r "pbase", .star (.r "psuffix")] :=
    rhs_of (n := "place") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨ks, ss, kids, _⟩ := seq_ref shape
  have empty := base_empty (ks := ks) (good.kid (by rw [kids]; exact List.mem_cons_self)
    (by change "pbase" ≠ ""; decide))
  rw [kids, List.drop_succ_cons, List.drop_zero] at all
  have keep : ss.filter (·.prod == "psuffix") = ss :=
    List.filter_eq_self.mpr fun k hk => beq_iff_eq.mpr (all k hk)
  have same : ss.flatMap borrowStep = ss.flatMap stepAtoms := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro s hs
    have valid := good.kid (k := s) (by rw [kids]; exact List.mem_cons_of_mem _ hs)
      (by rw [all s hs]; decide)
    exact (step_order valid (all s hs)).1
  unfold children
  rw [kids, List.flatMap_cons, empty, List.nil_append]
  change ss = ss.filter (·.prod == "psuffix") ∧ ss.flatMap borrowStep = ss.flatMap stepAtoms ∧
    ss.flatMap stepAtoms = (ss.filter (·.prod == "psuffix")).flatMap stepAtoms
  rw [keep]
  exact ⟨rfl, same, rfl⟩

/-- Gathering steps cannot silently drop one. Flattening after the
reader gives the same ordered atoms as reading after flattening. -/
theorem gather_step_atoms {w : Where} {fuel : Nat} {ss : List Tree}
    (all : ∀ s ∈ ss, Good s ∧ s.prod = "psuffix" ∧ s.size ≤ fuel + 1) :
    (ss.flatMap stepAtoms).mapM (fun a => (atomAt fuel w a).1) =
      some ((gather (stepAt (fuel + 1) w) ss).1.flatMap recordedAtoms) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨good, kind, small⟩ := all s List.mem_cons_self
    obtain ⟨step, read, _⟩ := (atoms_ok (fuel + 1)).2.2 w s good kind small
    have head := step_atoms_at good kind read
    have tail := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, List.mapM_append, head, tail]
    unfold gather
    rw [List.filterMap_cons, read]
    rfl

private theorem outer_steps {p : Tree} {w : Where} {fuel : Nat}
    (clean : (placeAt (fuel + 1) w p).2.unread = []) :
    (placeAt (fuel + 1) w p).1.steps = (gather (stepAt fuel w) (children p "psuffix")).1 := by
  rw [placeAt] at clean ⊢
  dsimp only at clean ⊢
  cases base : child? p "pbase" with
  | none => rfl
  | some b =>
    rw [base] at clean
    dsimp only at clean ⊢
    cases ident : leaf? b .ident with
    | none => rfl
    | some x =>
      rw [ident] at clean
      dsimp only at clean ⊢
      split
      · rename_i entry
        rw [ite_eq_left entry] at clean
        cases clean
      · rfl

theorem place_atoms_at {p : Tree} {w : Where} {fuel : Nat}
    (good : Good p) (kind : p.prod = "place") (small : p.size ≤ fuel + 2)
    (clean : (placeAt (fuel + 2) w p).2.unread = []) :
    (p.kids.flatMap stepAtoms).mapM (fun a => (atomAt fuel w a).1) =
      some ((placeAt (fuel + 2) w p).1.steps.flatMap recordedAtoms) := by
  rw [(place_order good kind).2.2, outer_steps clean]
  apply gather_step_atoms
  intro s hs
  have found := good.childIn hs
  have := found.size
  exact ⟨found.good, found.prod, by omega⟩

/-- Only an explicit borrow contributes offsets here. Reading a
reference variable does not replay the offsets of its formation. -/
def borrowAtoms : AtomW → List AtomW
  | .borrow p => p.steps.flatMap recordedAtoms
  | _ => []

theorem borrow_atoms_at {a : Tree} {w : Where} {fuel : Nat} {actual : AtomW}
    (good : Good a) (kind : a.prod = "atom") (small : a.size ≤ fuel + 3)
    (clean : (atomAt (fuel + 3) w a).2.unread = [])
    (read : (atomAt (fuel + 3) w a).1 = some actual) :
    (offsetsOf a).mapM (fun t => (atomAt fuel w t).1) = some (borrowAtoms actual) := by
  obtain ⟨ks, rfl⟩ := DescribeProof.RootTypes.node_of kind (by decide)
  have plain : ∀ t : Tree, child? t "borrow_expr" = none →
      (atomAt (fuel + 3) w t).1 = some actual → borrowAtoms actual = [] := by
    intro t absent found
    rw [atomAt, absent] at found
    cases lit : leaf? t .literal with
    | some tok =>
      rw [lit] at found
      cases found
      rfl
    | none =>
      rw [lit] at found
      cases place : child? t "place" with
      | none => rw [place] at found; cases found
      | some p =>
        rw [place] at found
        dsimp only at found
        split at found <;> cases found <;> rfl
  rcases DescribeProof.atom_kids (ak := ks) good.derived with
    ⟨tok, rfl⟩ | ⟨op, p, rfl⟩ | ⟨p, rfl⟩ | ⟨b, rfl⟩
  · rw [plain _ (by rfl) read]; rfl
  · rw [plain _ (by rfl) read]; rfl
  · rw [plain _ (by rfl) read]; rfl
  have outer := good.child (p := "borrow_expr") (k := .node "borrow_expr" b) rfl
  obtain ⟨tok, ps, rfl⟩ := DescribeProof.borrow_kids (bk := b) outer.good.derived
  have inner := outer.good.child (p := "place") (k := .node "place" ps) rfl
  have room : (Tree.node "place" ps).size ≤ fuel + 2 := by
    have := outer.size
    have := inner.size
    omega
  change some (AtomW.borrow (placeAt (fuel + 2) w (.node "place" ps)).1) = some actual at read
  cases read
  have steps := place_atoms_at (w := w) inner.good inner.prod room clean
  rw [← (place_order inner.good inner.prod).2.1] at steps
  cases ps <;> exact steps

end Kernel.ReadRecords
