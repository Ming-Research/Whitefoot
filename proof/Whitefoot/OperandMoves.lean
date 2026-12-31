module

public import Whitefoot.DescriptorShape
public import Whitefoot.Rows

/-!
# Which operands consume

Evaluating an operand changes the store only where it consumes: at a `move`,
which the operand is or an offset inside it writes [GRAM-13]. These functions
find one along the way `withAtom` evaluates the operand. SHARE-2's judgment
asks it of a guard's operands (`movesOf`), and the statements about an infix
operation's second operand ask it of the first (`ReferentOperand.lean`).
-/

@[expose] public section


namespace Kernel

mutual
/-- No consumption by this atom or by the offsets it evaluates. The fuel
counts down as in `withAtom`. Running out of fuel stops before a move. -/
def atomKeepsStore : Nat → Tree → Bool
  | 0, _ => true
  | fuel + 1, a =>
    match a.kids with
    | [.leaf _] => true
    | [.leaf _, _] => false
    | [.node "borrow_expr" [_, p]] =>
      match runBorrow? p with
      | some run => runKeepsStore fuel run
      | none =>
        ((placeKeepsStore fuel p &&
          match namedLast? p with
          | some (b, _) =>
            match referentHolder? b with
            | some holder => placeKeepsStore fuel holder
            | none => true
          | none => true) &&
          match placedLast? p with
          | some (m, _, set) => placeKeepsStore fuel m && placeKeepsStore fuel set
          | none => true) &&
        -- A descriptor borrow evaluates its base and final offset directly.
        (placeKeepsStore fuel (.node p.prod p.kids.dropLast) &&
         placeKeepsStore fuel (.node p.prod p.kids.dropLast.dropLast) &&
         match p.kids.getLast? with
         | some s =>
           match s.kids with
           | [.leaf _, .node "atom" a, .leaf _] => atomKeepsStore fuel (.node "atom" a)
           | _ => true
         | none => true)
    | [p] =>
      placeKeepsStore fuel p &&
        match namedLast? p with
        | some (b, _) =>
          placeKeepsStore fuel b &&
            ((match runBorrow? b with
              | some run => runKeepsStore fuel run
              | none => true) &&
              ((match referentHolder? b with
                | some holder => placeKeepsStore fuel holder
                | none => true) &&
                (atomKeepsStore fuel (borrowAtom b) && placeKeepsStore fuel ((pagedOwner? b).getD b))))
        | none => true
    | _ => true

/-- Forming a run evaluates its base, then its endpoints. -/
def runKeepsStore : Nat → RunBorrow → Bool
  | 0, _ => true
  | fuel + 1, run =>
    placeKeepsStore fuel (run.holder.getD run.base) && (atomKeepsStore fuel run.lo && atomKeepsStore fuel run.hi)

/-- Selecting a place evaluates the offsets along its path. -/
def placeKeepsStore : Nat → Tree → Bool
  | 0, _ => true
  | fuel + 1, p => stepsKeepStore fuel p.kids.tail

/-- A step of a name evaluates nothing, a subscript its offset and a range
step its endpoints. A range reference's referent step goes on with the step
that follows it [REF-4]. -/
def stepsKeepStore : Nat → List Tree → Bool
  | 0, _ | _ + 1, [] => true
  | fuel + 1, s :: rest =>
    stepsKeepStore fuel rest &&
      match s.kids with
      | [.leaf _] =>
        match rest with
        | [] => true
        | s' :: more =>
          if hasNode s'.kids "range_tail" then rangeKeepsStore fuel s' more
          else elementKeepsStore fuel (s' :: more)
      | .leaf _ :: a :: more =>
        if hasNode more "range_tail" then rangeKeepsStore fuel s rest else atomKeepsStore fuel a
      | _ => true

/-- A range step evaluates its endpoints, then the steps below its run. -/
def rangeKeepsStore : Nat → Tree → List Tree → Bool
  | 0, _, _ => true
  | fuel + 1, s, rest =>
    match rangeEnds? s with
    | some (a, b) => atomKeepsStore fuel a && (atomKeepsStore fuel b && elementKeepsStore fuel rest)
    | none => true

/-- A run's subscript evaluates its offset, then the steps below the
element. -/
def elementKeepsStore : Nat → List Tree → Bool
  | 0, _ | _ + 1, [] => true
  | fuel + 1, s :: rest =>
    match s.kids with
    | .leaf _ :: a :: _ => atomKeepsStore fuel a && stepsKeepStore fuel rest
    | _ => true
end

/-- The operands of an expression that consume, in order. -/
def movesOf (fuel : Nat) (e : Tree) : List Tree := (operandsOf e).filter fun a => !atomKeepsStore fuel a

end Kernel

namespace Kernel

theorem keeps_descriptor {n : Nat} {a p : Tree} {x : Tree} {cells} {d}
    (kids : a.kids = [.node "borrow_expr" [x,p]]) (found : runBorrow? p = none)
    (desc : descriptorBorrow? cells p = some d) (safe : atomKeepsStore (n+1) a = true) :
    placeKeepsStore n d.base = true ∧ ∀ i, d.index = some i → atomKeepsStore n i = true := by
  simp only [atomKeepsStore, kids, found] at safe
  obtain ⟨bases,idx⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).2
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp bases
  obtain ⟨s,last,h⟩ := descriptor_shape desc
  rcases h with ⟨_,_,_,e,b⟩ | ⟨_,a,_,k,e,b⟩
  · simp [e,b,one]
  · refine ⟨?_,?_⟩
    · rcases b with b | ⟨_,_,_,_,_,b⟩
      · exact b.symm ▸ one
      · exact b.symm ▸ two
    · simpa only [e, Option.some.injEq, forall_eq'] using
        (show atomKeepsStore n (.node "atom" a) = true by simpa only [last,k] using idx)

end Kernel
