module

public import Whitefoot.RelFrames

/-!
# The names a clause reads through

A clause reads through a name where it selects the referent of the reference
the name holds, at the point or at entry (`StatedThrough`). A name it holds
alone it does not read through. The simulation between two frames
(`RelSubst.sim_through`) asks that a reference leads alike in both only of
these names.
-/

@[expose] public section


namespace Kernel

namespace ReadMapProof

/-- The name a term is, under its entry formers alone. -/
def bareName : Term → Option String
  | .name x => some x
  | .entry t => bareName t
  | _ => none

/-- A term holds the name it is under its entry formers. -/
theorem bareName_occ : ∀ (t : Term) (x : String), bareName t = some x → x ∈ Frames.occ t
  | .name y, x, h => by
    simp only [bareName, Option.some.injEq] at h
    simp [Frames.occ, h]
  | .entry t, x, h => bareName_occ t x h
  | .lit .., _, h | .flt .., _, h | .field .., _, h | .payload .., _, h | .deref _, _, h | .index .., _, h
  | .measure .., _, h | .row .., _, h | .add .., _, h | .sub .., _, h | .mul .., _, h => by simp [bareName] at h

end ReadMapProof

namespace ClauseRoots

open ReadMapProof

mutual
/-- The term selects the referent of the name `x`, at the point or at entry. -/
def Through (x : String) : Term → Prop
  | .lit .. => False
  | .flt .. => False
  | .name _ => False
  | .entry t => Through x t
  | .field t _ => Through x t
  | .payload t _ _ => Through x t
  | .deref t => bareName t = some x ∨ Through x t
  | .index t i => Through x t ∨ Through x i
  | .measure t _ => Through x t
  | .row _ _ args => ThroughTs x args
  | .add a b => Through x a ∨ Through x b
  | .sub a b => Through x a ∨ Through x b
  | .mul a b => Through x a ∨ Through x b

/-- The same of operands. -/
def ThroughTs (x : String) : Terms → Prop
  | .nil => False
  | .cons t r => Through x t ∨ ThroughTs x r
end

/-- The same of a relation. -/
def RelThrough (x : String) : Rel → Prop
  | .truth1 _ a => RelThrough x a
  | .truth2 _ a b => RelThrough x a ∨ RelThrough x b
  | .cmp _ a b => Through x a ∨ Through x b
  | .defined _ a b => Through x a ∨ Through x b
  | .paired a b => Through x a ∨ Through x b
  | .isV t _ _ => Through x t
  | .unchanged t => Through x t
  | .bare t => Through x t

/-- An end of a range selects the referent of `x`, or `leaf` holds, with no
binder before it of that name. -/
def BindersThrough (x : String) (leaf : Prop) : List Binder → Prop
  | [] => leaf
  | b :: bs => (Through x b.lo ∨ Through x b.hi) ∨ (b.var ≠ x ∧ BindersThrough x leaf bs)

/-- The clause selects the referent of the name `x`, which its own binders do
not bind there. -/
def StatedThrough (x : String) : Stated → Prop
  | .rel r => RelThrough x r
  | .range c => BindersThrough x (∃ g ∈ c.guards ++ c.concl, RelThrough x g) c.binders

theorem BindersThrough.mono {x : String} {p q : Prop} (h : p → q) :
    ∀ {bs : List Binder}, BindersThrough x p bs → BindersThrough x q bs
  | [], hp => h hp
  | _ :: _, hp => hp.imp id fun r => ⟨r.1, BindersThrough.mono h r.2⟩

/-- What the ranges before a binder and its own ends read, a clause with that
binder reads. -/
theorem BindersThrough.before {x : String} {leaf : Prop} {b : Binder} {post : List Binder} :
    ∀ {pre : List Binder}, BindersThrough x (Through x b.lo ∨ Through x b.hi) pre →
      BindersThrough x leaf (pre ++ b :: post)
  | [], h => .inl h
  | _ :: _, h => h.imp id fun r => ⟨r.1, BindersThrough.before r.2⟩

/-! ## A clause holds the names it reads through -/

mutual
/-- A term holds the names it reads through. -/
theorem through_occ {x : String} : ∀ t : Term, Through x t → x ∈ Frames.occ t
  | .lit .., h | .flt .., h | .name _, h => by simp [Through] at h
  | .entry t, h | .field t _, h | .payload t _ _, h | .measure t _, h => by
    simp only [Through] at h
    simp only [Frames.occ]
    exact through_occ t h
  | .deref t, h => by
    simp only [Through] at h
    simp only [Frames.occ]
    exact h.elim (bareName_occ t x) (through_occ t)
  | .index a b, h | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Through] at h
    simp only [Frames.occ, List.mem_append]
    exact h.imp (through_occ a) (through_occ b)
  | .row _ _ args, h => by
    simp only [Through] at h
    simp only [Frames.occ]
    exact throughs_occ args h

theorem throughs_occ {x : String} : ∀ ts : Terms, ThroughTs x ts → x ∈ Frames.occs ts
  | .nil, h => by simp [ThroughTs] at h
  | .cons t r, h => by
    simp only [ThroughTs] at h
    simp only [Frames.occs, List.mem_append]
    exact h.imp (through_occ t) (throughs_occ r)
end

end ClauseRoots
end Kernel
